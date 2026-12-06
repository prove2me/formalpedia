-- Prove2me | solution 1 for ssc_d1_machine_port_form
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:05:58.903337+00:00
-- url     : https://prove2.me/submissions/661ed465-1c51-49ae-99a0-255e010a2ef6

import Definitions.hex_82.hex_64.Def_SscFormRun

open Ssc Ssc.D1 Ssc.WordCode Ssc.D1.WordRing Ssc.D1.WordPlan Ssc.D1.CoefficientProgram

/-- Read a serialized linear form of a packet, select the requested port bits and add the
encoded coefficients that contribute. The following field of the packet remains available. -/
theorem solution {v w : ℕ} {A R : Type} [CommRing R] (K : Kernel v)
    (params : Store v) (ops : RingCode A) (codec : TapeCodec A)
    (valid : Implements K params ops codec.write) (fixed : ∀ z,(codec.write z).length=w)
    (read : A→R) (alg : ops.Correct read) (inj : Function.Injective read)
    (bits tail : List Bool) (form : PortForm A) (s : Store (v+32))
    (config : Agrees K.settings (s ∘ internal v) params)
    (src : s (publicPort v 0)=(TapeCodec.form codec).write form++tail)
    (assignment : s (publicPort v 1)=bits) (width : (s (publicPort v 2)).length=w)
    (zero : s (publicPort v 3)=codec.write ops.zero) :
    let t := (FormMachine.program K).proc.result s
    t (publicPort v 0)=tail ∧ t (publicPort v 4)=codec.write (ops.formAt bits form) := by
  have state := FormMachine.run K params ops codec valid fixed bits tail form s config src assignment width zero
  have eq : form.foldl (FormMachine.update ops bits) ops.zero=ops.formAt bits form := by
    apply inj
    simpa [alg.1] using FormMachine.value ops read alg bits form ops.zero
  exact ⟨state.input,state.current.trans (congrArg codec.write eq)⟩

-- Prove2me | solution 1 for GlobalTheory.KerDia.SharpPoly.eval_detP
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:17:54.504195+00:00
-- url     : https://prove2.me/submissions/d9b70ba0-07de-4e52-b2fb-73cba850a4c3

import Definitions.hex_99.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_KmapEq
import Definitions.hex_16.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SharpMemRange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms Formalism.L2.Ker GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.KerDia
attribute [local instance] GlobalTheory.Mem.Col2.starE
noncomputable section
open GlobalTheory GlobalTheory.KerDia GlobalTheory.KerDia.SharpPoly
theorem solution {ι : Type} {n : ℕ} (y : ι → Matrix (Fin n) (Fin n) ℂ) (τ : ι) :
    MvPolynomial.eval (fun x : ι × Fin n × Fin n => y x.1 x.2.1 x.2.2) (detP n τ) = (y τ).det := by
  unfold detP
  rw [RingHom.map_det]
  congr 1
  ext a b
  simp

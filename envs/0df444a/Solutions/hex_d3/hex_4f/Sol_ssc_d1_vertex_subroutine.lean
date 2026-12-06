-- Prove2me | solution 1 for ssc_d1_vertex_subroutine
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:56:24.27625+00:00
-- url     : https://prove2.me/submissions/5916eb89-7cb0-4d77-a5d0-245a4397e71c

import Definitions.hex_b7.hex_c1.Def_SscContraction
import Theorems.hex_fe.hex_70.Thm_ssc_tm_subroutine_call


theorem solution {q : ℕ} (M : Ssc.Machine q) (A b : ℕ) (I : Ssc.D1.Input) (entry : Ssc.D1.Entry I)
    (ev : Ssc.D1.Evaluates M A b I entry) (v : Ssc.D1.Vertex I) (args : List Bool) (arity : args.length=(Ssc.D1.ports I v).length)
    (base : ℤ) (start : Ssc.Cfg q × ℤ) :
    let N := I.s+(Ssc.D1.encode I).length+2
    let space := N^b
    let bits := I.ell*I.prec
    Ssc.SameInterval base (-(space:ℤ)) ((space:ℤ)+bits) (Turing.TM0.init (Ssc.D1.query I v args),0) start →
      ∃ (t : ℕ) (finish : Ssc.Cfg q × ℤ),
        Ssc.Segment M (-(space:ℤ)+base) (((space:ℤ)+bits)+base) start t finish ∧
        Turing.TM0.step M finish.1=none ∧ Ssc.outputAt finish.1 (Ssc.D1.record I (entry v args)) ∧
        (t:ℝ)≤(N:ℝ)^b*(2:ℝ)^((A:ℝ)*(I.s:ℝ)^(9/10:ℝ)) ∧
        ∀ addr : ℤ, (addr < -(space : ℤ) + base ∨ (space : ℤ) + (bits : ℤ) + base < addr) →
          Ssc.cell finish addr = Ssc.cell start addr := by
  let N := I.s+(Ssc.D1.encode I).length+2
  dsimp only
  intro prepared
  obtain ⟨t,run,bound⟩ := ev v args arity
  have lengthBound : (Ssc.D1.record I (entry v args)).length=I.ell*I.prec := by
    simp [Ssc.D1.record,List.length_flatMap,List.sum_replicate]
  obtain ⟨finish,word,segment,halt,output,ident,_,untouched⟩ := ssc_tm_subroutine_call M (Ssc.D1.query I v args)
    (fun word => word=Ssc.D1.record I (entry v args)) t (N^b) (I.ell*I.prec) run
    (fun word eq => eq ▸ lengthBound.le) base start prepared
  exact ⟨t,finish,segment,halt,ident ▸ output,bound,untouched⟩

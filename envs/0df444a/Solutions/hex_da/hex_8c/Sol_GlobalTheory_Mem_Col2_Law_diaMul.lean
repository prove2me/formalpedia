-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.Law.diaMul
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:24:31.888691+00:00
-- url     : https://prove2.me/submissions/049c6024-603d-44d4-adf6-f8e2c033eae8

import Mathlib
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_8c.hex_93.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExtUHInjective
import Theorems.hex_93.hex_3c.Thm_GlobalTheory_Mem_Col2_Law_val_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Matrix
open GlobalTheory.Mem.Col2.Law
open Formalism.L2.Forms
variable {E K ι : Type} [Field E] [NumberField E] [StarRing E] [Field K] [NumberField K] [StarRing K] [Fintype ι] {R : Ranks}
  {I : ChainIn E K ι R} (J : AtIn I) (emb : ι → E →+* K) (σ : K →+* ℂ)
theorem solution (h : J.Ok) : J.LawDiaMul emb σ := by
  intro P a a'
  ext1 φ
  funext c
  obtain ⟨b, q⟩ := c
  show (I.S 0).trTo emb σ b ((J.A 0).dia b P (a * a') ((I.S 0).rp b q)) (φ ((I.S 0).cl b ((J.A 0).dia b P (a * a') ((I.S 0).rp b q)))) =
    (I.S 0).tr emb σ b ((I.S 0).mv b ((J.A 0).dia b P a ((I.S 0).rp b q)))
      ((I.S 0).trTo emb σ b ((J.A 0).dia b P a' ((I.S 0).rep ((I.S 0).cl b ((J.A 0).dia b P a ((I.S 0).rp b q)))))
        (φ ((I.S 0).cl b ((J.A 0).dia b P a' ((I.S 0).rep ((I.S 0).cl b ((J.A 0).dia b P a ((I.S 0).rp b q))))))))
  rw [← val_smul (I.S 0) emb σ h.free0, ← (h.lev 0).dia_act, (I.S 0).mv_smul, ← (h.lev 0).dia_mul, mul_comm a a']

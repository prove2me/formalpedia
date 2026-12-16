-- Prove2me | Theorems.hex_3c.hex_f3.Thm_GlobalTheory_TwTop_phiTop_rowLevTop
-- name    : GlobalTheory.TwTop.phiTop_rowLevTop
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T18:05:46.494008+00:00
-- url     : https://prove2.me/theorems/3cf383e9-93b6-5f34-bdcd-be377ab94f26
-- title:
--   Tw Top: phi Top row Lev Top
-- statement:
--   The Tw Top construction uses the phi Top row Lev Top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LastStepLocalFactorTargetLawTopLevel.lean#L30-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LastStepLocalFactorTargetLawTopLevel.lean#L30-L53

import Mathlib
import Definitions.hex_68.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_XiTopEqProd
import Definitions.hex_c1.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SmulCompSmul
import Definitions.hex_b5.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChartPointRightTranslateByLevelCoupledStep
import Definitions.hex_b4.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LastStepLocalFactorTargetLawTopLevel
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.MainNotions Formalism.L2.Ker GlobalTheory.TwU GlobalTheory.TwV GlobalTheory.TwTop GlobalTheory.TopStep
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.TwTop
open GlobalTheory.DatumLaw GlobalTheory.TopLaw
variable {X : Fields} {Pr : Primes X} {R : Ranks} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ} {mu : Tup X.F X.E X.K S}
  {cst : LocCst X (rowSG Pr sel mu)} {m2 : ℕ}

theorem GlobalTheory.TwTop.phiTop_rowLevTop (hm : R.m = m2 + 2) (sharp : Bool) {P : HeightOneSpectrum (𝓞 X.E)} (hP : P ∈ Pr.vGs)
    {g : Sp X.E ((R.N R.m - 1) + 0) ≃ₗ[X.E] Sp X.E ((R.N R.m - 1) + 0)} (hg : g ∈ rowLevTop Pr R sharp (R.N R.m) P)
    (x : HomE X.E (R.N (m2 + 1) + cOf R (m2 + 1)) ((R.N R.m - 1) + 0)) :
    PhiTop Ch mu sharp m2 P (g.toLinearMap ∘ₗ x) * LocE.unitV (chiP Ch P (m2 + 1)) ((LinearEquiv.det g : X.Eˣ) : X.E) =
      rowChrTop Ch mu sharp R.m (R.N R.m) P g.toLinearMap * PhiTop Ch mu sharp m2 P x := by sorry

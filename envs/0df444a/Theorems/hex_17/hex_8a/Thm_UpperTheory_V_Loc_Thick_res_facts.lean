-- Prove2me | Theorems.hex_17.hex_8a.Thm_UpperTheory_V_Loc_Thick_res_facts
-- name    : UpperTheory.V.Loc.Thick.res_facts
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T05:41:31.131506+00:00
-- url     : https://prove2.me/theorems/178a1c44-03b5-5302-b2c1-0966f8b92851
-- title:
--   Thick: res facts
-- statement:
--   The Thick construction uses the res facts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/TypeDeformPer.lean#L159-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/TypeDeformPer.lean#L159-L180

import Definitions.hex_29.hex_cc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_LocalPublishedTheorems
import Definitions.hex_7e.hex_5c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_TypeDeformAlg
import Definitions.hex_49.hex_d0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IsCrIff
import Definitions.hex_6b.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlochKatoRightExact
import Definitions.hex_35.hex_af.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RestrictCrystallineDeRhamFiniteExt
import Definitions.hex_fe.hex_80.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_TypeDeformPer
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct Module UpperTheory.V.Loc
open UpperTheory UpperTheory.V UpperTheory.V.Loc UpperTheory.V.Loc.Thick
variable {l : ℕ} [Fact l.Prime]
variable {LL : Type} [Field LL] [Algebra ℚ_[l] LL] [FiniteDimensional ℚ_[l] LL]
  {V V' : Type} [AddCommGroup V] [Module LL V] [Module ℚ_[l] V] [IsScalarTower ℚ_[l] LL V] [FiniteDimensional LL V]
  [AddCommGroup V'] [Module LL V'] [Module ℚ_[l] V'] [IsScalarTower ℚ_[l] LL V'] [FiniteDimensional LL V']
open GlobalTheory.BKRightExact

theorem UpperTheory.V.Loc.Thick.res_facts (K K' : FinExt l) (h : K.1 ≤ K'.1) (ρ : Representation LL ↥(GK K) V) :
    (IsCrys ((PP l).PD K) ρ → IsDR ((PP l).PD K) ρ) ∧
      (IsCrys ((PP l).PD K) ρ → IsCrys ((PP l).PD K') (ρ.comp (incl h) : Representation LL ↥(GK K') V)) ∧
      (IsDR ((PP l).PD K') (ρ.comp (incl h) : Representation LL ↥(GK K') V) → IsDR ((PP l).PD K) ρ) := by sorry

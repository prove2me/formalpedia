-- Prove2me | Theorems.hex_27.hex_c8.Thm_GlobalTheory_Published_DepthZeroTypeModel_v_lt_one
-- name    : GlobalTheory.Published.DepthZeroTypeModel.v_lt_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T22:49:02.155214+00:00
-- url     : https://prove2.me/theorems/27c8f6fd-9018-5ae6-88b5-e740ad04a584
-- title:
--   Depth Zero Type Model: v lt one
-- statement:
--   The Depth Zero Type Model construction uses the v lt one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/RestrictMem.lean#L15-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/RestrictMem.lean#L15-L27

import Mathlib
import Definitions.hex_cf.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DepthZeroTypeInertia_4c9c4d72e43f0fb4
import Definitions.hex_13.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__TauOneCharacter_88bac91904664109
import Definitions.hex_80.hex_a0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__RestrictMem_e72bf1a192a29d5e
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial GlobalTheory.WeilDeligne GlobalTheory.LocGL GlobalTheory.LocLanglands GlobalTheory.GLq
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.DepthZeroTypeModel
open GlobalTheory.SerSys.TameGen GlobalTheory.Published.DepthZeroModel
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] {g : ℕ} [Fact g.Prime]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}

theorem GlobalTheory.Published.DepthZeroTypeModel.v_lt_one (i : ℚ_[g] ≃+* w.adicCompletion E) (hi : Continuous i) {k : ℚ_[g]} (hk : ‖k‖ < 1) :
    Valued.v (i k) < 1 := by sorry

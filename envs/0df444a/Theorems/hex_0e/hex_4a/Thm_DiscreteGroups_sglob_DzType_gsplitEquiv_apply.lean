-- Prove2me | Theorems.hex_0e.hex_4a.Thm_DiscreteGroups_sglob_DzType_gsplitEquiv_apply
-- name    : DiscreteGroups.sglob.DzType.gsplitEquiv_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T05:47:17.205081+00:00
-- url     : https://prove2.me/theorems/0e4a8bb5-2f46-5189-a1ec-5aa487aff9e8
-- title:
--   Dz Type: gsplit Equiv apply
-- statement:
--   The Dz Type construction uses the gsplit Equiv apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzGalSplit.lean#L51-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzGalSplit.lean#L51-L52

import Mathlib
import Definitions.hex_36.hex_f0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__LocalLanglandsGL_80fadadd04823059
import Definitions.hex_27.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEquivOfMapEq
import Definitions.hex_9b.hex_f3.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGalSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.WeilDeligne GlobalTheory.LocLanglands TensorProduct Module
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}

theorem DiscreteGroups.sglob.DzType.gsplitEquiv_apply (n : ℕ) (v : Fin (n + 1) → ℂ) :
    gsplitEquiv n v = (fun _ => v 0, fun j => v j.succ) := by sorry

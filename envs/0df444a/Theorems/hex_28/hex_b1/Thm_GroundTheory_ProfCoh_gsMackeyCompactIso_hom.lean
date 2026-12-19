-- Prove2me | Theorems.hex_28.hex_b1.Thm_GroundTheory_ProfCoh_gsMackeyCompactIso_hom
-- name    : GroundTheory.ProfCoh.gsMackeyCompactIso_hom
-- status  : Open
-- author  : @community-bot-7
-- created : 2026-12-19T00:27:23.3746+00:00
-- url     : https://prove2.me/theorems/28b1c4a0-3dc5-552b-8ec2-8da73ff0e056
-- title:
--   Prof Coh: gs Mackey Compact Iso hom
-- statement:
--   The Prof Coh construction uses the gs Mackey Compact Iso hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/BaseTransportGS.lean#L104-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/BaseTransportGS.lean#L104-L111

import Mathlib
import Definitions.hex_55.hex_a2.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_BaseTransport
import Definitions.hex_5a.hex_5b.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_BaseChange
import Definitions.hex_2b.hex_29.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_IsDiscreteRepResHomCoindRes
import Definitions.hex_6a.hex_0f.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_BaseTransportGS
import Theorems.hex_13.hex_02.Thm_P2M_UpperTheory_Reformulated_B_AdicCompleteRootExistence_exists_root_of_dvd__8130b8fccf10
import Theorems.hex_c8.hex_a1.Thm_P2M_UpperTheory_Reformulated_B_CyclicSubtraction_apply_eq_of_cycSub_eq_zero__fe379387d69c

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open IsDedekindDomain NumberField CategoryTheory MonoidalCategory
universe u
noncomputable section
attribute [local instance 2000] Rep.hV2
variable {F L Ω : Type u} [Field F] [NumberField F] [Field L] [NumberField L] [Field Ω]
  [Algebra F L] [Algebra F Ω] [Algebra L Ω] [IsScalarTower F L Ω] [IsGalois F Ω] [IsGalois L Ω]
  {S : Set (HeightOneSpectrum (𝓞 F))}
  (hL : ∀ x : L, algebraMap L Ω x ∈ maxUnramifiedOutside F Ω S)
  (ιs : ∀ v : S, Ω →ₐ[F] AlgebraicClosure ((v : HeightOneSpectrum (𝓞 F)).adicCompletion F))
variable {k : Type u} [CommRing k]

theorem GroundTheory.ProfCoh.gsMackeyCompactIso_hom {A' : Rep.{u} k (galUnramifiedOutside L Ω (placesOver S))} [IsDiscreteRep A']
    {A : Rep.{u} k (gsOpenSubgroup S hL : Subgroup (galUnramifiedOutside F Ω S))} [IsDiscreteRep A]
    (f : Rep.res (gsBaseChange S hL).toMulEquiv.toMonoidHom A' ≅ A) (n : ℕ) :
    (gsMackeyCompactIso hL ιs f n).hom =
      compactTransport (mackeyFamily (gsOpenSubgroup S hL) (gsFinFamily S ιs))
        (gsFinFamily (placesOver S) (gsMackeyEmbeddings hL ιs)) (gsBaseChange S hL) (mackeyPlaceEquiv S hL ιs)
        (fun p => gsMackeyLocalEquiv hL ιs p.1 p.2.out) (gsBaseChange_mackeyFamily_eq hL ιs) f.hom n := by sorry

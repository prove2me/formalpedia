-- Prove2me | solution 1 for GroundTheory.ProfCoh.ideleEmbedding_snd_of_below_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:31:40.975488+00:00
-- url     : https://prove2.me/submissions/8e026675-5c10-4c89-8ba5-c0e9c54ed3c2

import Mathlib
import Definitions.hex_43.hex_74.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleLimits_LocalTransition
import Definitions.hex_29.hex_a5.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleLimits_Components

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
open CategoryTheory NumberField IntermediateField IsDedekindDomain GroundTheory.Global
  GroundTheory.Global.AdeleBaseChange FiniteSubfield IdeleLimit SemiLocal GroundTheory.Global.IdeleGroup
open scoped Pointwise NumberField.LiesOver NumberField.AdeleRing
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
set_option synthInstance.maxHeartbeats 200000
variable {K F : FiniteSubfield} [Fact (K ≤ F)] [F.1.fixingSubgroup.Normal]
variable {v : HeightOneSpectrum (𝓞 K.1)} (w : PlacesOver F.1 v)
omit [Fact (K ≤ F)] [F.1.fixingSubgroup.Normal]
namespace GroundTheory.ProfCoh
theorem _root_.solution {E : FiniteSubfield} [Algebra F.1 E.1]
    (w' : HeightOneSpectrum (𝓞 E.1)) (u : HeightOneSpectrum (𝓞 F.1)) (hu : below F.1 w' = u)
    [w'.asIdeal.LiesOver u.asIdeal] (x : IdeleGroup F.1) :
    ((ideleEmbedding F.1 E.1 x : IdeleGroup E.1) : 𝔸[E.1]).2 w' =
      SemiLocal.completionMap u w' ((x : 𝔸[F.1]).2 u) := by
  subst hu
  rfl
end GroundTheory.ProfCoh

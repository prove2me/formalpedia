-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.GE.Extend.extMap_app_eq_zero_of_disjoint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T19:47:05.46848+00:00
-- url     : https://prove2.me/submissions/4f61f714-c285-4a86-944f-70bec9187d9d

import Mathlib
import Definitions.hex_e1.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformVanishing
import Definitions.hex_62.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedSystemRestrictionSubobject
import Definitions.hex_fb.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubobjectLeOfAffineCover
import Definitions.hex_e3.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuasicoherentSupSections
import Definitions.hex_ce.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdealPowerSubobjectSections
import Definitions.hex_94.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArtinReesClosedSystem
import Definitions.hex_b3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RestrictPullbackIsoHomAppPullbackSections
import Definitions.hex_99.hex_94.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_QcohLocal
import Definitions.hex_f1.hex_ea.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_QcqsPushforward
import Definitions.hex_5d.hex_d4.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_HasFiniteBiproductsModules
import Definitions.hex_af.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedSystemRestrictionOpen
import Theorems.hex_07.hex_bf.Thm_GlobalTheory_CompanionTheory_GE_Extend_extMap_app
import Theorems.hex_2f.hex_dd.Thm_GlobalTheory_QCoh_IsFlatOver_restrict
import Theorems.hex_45.hex_60.Thm_GroundTheory_Arith_SchemeCoh_IsBasisOn_restrict


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.Extend
variable {X : Scheme.{0}} (O : X.Opens) {P : X.Modules} {E : (O : Scheme.{0}).Modules}
namespace GlobalTheory.CompanionTheory.GE.Extend
theorem _root_.solution (f : P.restrict O.ι ⟶ E) (S : Subobject E)
    {T : Set (O : Scheme.{0})} (hT : Scheme.Modules.SupportedIn (cokernel S.arrow) T) (V : X.Opens)
    (hV : Disjoint (V : Set X) (O.ι '' T)) (x : Γ(P, V)) : (extMap O f S).app V x = 0 := by
  rw [extMap_app]
  refine hT _ ?_ _
  rw [Set.disjoint_left]
  intro y hy hyT
  exact Set.disjoint_left.1 hV hy ⟨y, hyT, rfl⟩
end GlobalTheory.CompanionTheory.GE.Extend

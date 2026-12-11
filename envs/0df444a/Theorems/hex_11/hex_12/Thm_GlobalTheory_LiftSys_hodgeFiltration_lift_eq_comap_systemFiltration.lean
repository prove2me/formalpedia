-- Prove2me | Theorems.hex_11.hex_12.Thm_GlobalTheory_LiftSys_hodgeFiltration_lift_eq_comap_systemFiltration
-- name    : GlobalTheory.LiftSys.hodgeFiltration_lift_eq_comap_systemFiltration
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T10:07:11.962898+00:00
-- url     : https://prove2.me/theorems/1112bd11-756f-5a44-a328-8d020788e7c6
-- title:
--   Lift Sys: hodge Filtration lift eq comap system Filtration
-- statement:
--   The Lift Sys construction uses the hodge Filtration lift eq comap system Filtration property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeFiltrationLiftEqComapSystemFiltration.lean#L40-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeFiltrationLiftEqComapSystemFiltration.lean#L40-L55

import Mathlib
import Definitions.hex_67.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SurjectiveOfIsPullbackSqZero
import Definitions.hex_ca.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsNoetherianRingDualNumber_cfe0f04a08bf1696
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_9d.hex_9e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__BijectiveCechDeRhamComparisonDegreeOne_e66aab1df6bb4c3a
import Definitions.hex_c5.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeCohomologyIsoPresentedCrystalStatement
import Definitions.hex_b9.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsProperGeometricallyConnectedSmoothNilpotentLif
import Definitions.hex_62.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StructureSheafComparisonInjective
import Definitions.hex_5c.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeFiltrationLiftEqComapSystemFiltration
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_c4.hex_97.Thm_GlobalTheory_FrameBiextId_hX
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_GenericFreeness_HasBasisAway_comap
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker
import Theorems.hex_73.hex_bf.Thm_GlobalTheory_Published_AbelianDeRham_Free_prim
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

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
open CategoryTheory AlgebraicGeometry KaehlerDifferential DividedPowers ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.DeRham GlobalTheory.SqLift GlobalTheory.LiftSys GlobalTheory.Published
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.LiftSys

theorem GlobalTheory.LiftSys.hodgeFiltration_lift_eq_comap_systemFiltration (H : CrystallineSmoothLift) (R R₀ : Type) [CommRing R] [CommRing R₀] (I : Ideal R)
    (hI : I ^ 2 = 0) (π : R →+* R₀) (hπ : Function.Surjective π) (hk : RingHom.ker π = I) (A₀ : Over (Sp R₀))
    [GrpObj A₀] (hA : IsProper A₀.hom) (hA' : GeometricallyConnected A₀.hom) (X : Over (Sp R))
    (i : A₀.left ⟶ X.left) (h : IsPullback i A₀.hom X.hom (spMap π)) (hX : Smooth X.hom) (S : Sys I π A₀.hom)
    (hP : S.Presents X.hom i) :
    primitiveCrystalHodgeLiftClasses (divided₂ hI) A₀ X i h.w = (S.K hI).comap (prim (divided₂ hI) (spMap π) A₀).subtype := by sorry

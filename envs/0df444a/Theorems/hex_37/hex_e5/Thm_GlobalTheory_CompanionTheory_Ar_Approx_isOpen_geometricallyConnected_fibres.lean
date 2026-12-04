-- Prove2me | Theorems.hex_37.hex_e5.Thm_GlobalTheory_CompanionTheory_Ar_Approx_isOpen_geometricallyConnected_fibres
-- name    : GlobalTheory.CompanionTheory.Ar.Approx.isOpen_geometricallyConnected_fibres
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T03:19:17.023419+00:00
-- url     : https://prove2.me/theorems/37e57197-77bf-54c3-9b2f-289d7c3f5443
-- title:
--   Approx: is Open geometrically Connected fibres
-- statement:
--   The Approx construction uses the is Open geometrically Connected fibres property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/IsOpenGeometricallyConnectedFibers.lean#L16-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/IsOpenGeometricallyConnectedFibers.lean#L16-L24

import Mathlib
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_e2.hex_8d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_AbelianSchemeQuotients_IsAbelianScheme
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_97.hex_5b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CubeTheorem_0981a103bc2b86e9
import Definitions.hex_28.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GeometricConnectednessGeneralizesStatement
import Definitions.hex_70.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ConnectedFibersStableUnderSpecializationStatement
import Definitions.hex_5c.hex_da.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ConstructibleStableOpenStatement
import Definitions.hex_d0.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsOpenGeometricallyConnectedFibers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Approx

theorem GlobalTheory.CompanionTheory.Ar.Approx.isOpen_geometricallyConnected_fibres :
    ∀ (k : Type) [CommRing k] [IsNoetherianRing k] (G : Over (Sp k)) [GrpObj G] [IsCommMonObj G],
      Smooth G.hom → IsProper G.hom →
      IsOpen {x : PrimeSpectrum k | GeometricallyConnected
        (pullback.snd G.hom (spMap (algebraMap k x.asIdeal.ResidueField)))} := by sorry

-- Prove2me | Theorems.hex_3a.hex_87.Thm_GlobalTheory_T_exists_keyDatum_polarisedAbelian_localDomain
-- name    : GlobalTheory.T.exists_keyDatum_polarisedAbelian_localDomain
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-09T21:10:51.861151+00:00
-- url     : https://prove2.me/theorems/3a87075d-63ec-5a55-8e04-79023b2d5cdc
-- title:
--   T: exists key Datum polarised Abelian local Domain
-- statement:
--   The T construction uses the exists key Datum polarised Abelian local Domain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsKeyDatumPolarisedAbelianLocalDomainStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsKeyDatumPolarisedAbelianLocalDomainStatement.lean#L12-L13

import Mathlib
import Definitions.hex_51.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsKeyDatumPolarisedAbelianLocalDomain
import Definitions.hex_95.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KeyPBIff
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_06.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffTopMonEqZero
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsKeyDatumPolarisedAbelianLocalDomainStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory GlobalTheory.LieHt GlobalTheory.Cartier GlobalTheory.ThetaOnto GlobalTheory.MBModel GlobalTheory.KeyCl GlobalTheory.Ex GlobalTheory.MBLow GlobalTheory.SecJet
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_keyDatum_polarisedAbelian_localDomain : ∀ (W : Type) [CommRing W] [IsDomain W] [IsNoetherianRing W] [IsLocalRing W] (P : PolAV (Sp W)), 1 ≤ P.g → ∃ y : KeyIn W, y.P = P := by sorry

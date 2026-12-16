-- Prove2me | Theorems.hex_12.hex_91.Thm_GlobalTheory_T_isAbelianScheme_genericFibre_injective_domain_map
-- name    : GlobalTheory.T.isAbelianScheme_genericFibre_injective_domain_map
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T14:16:05.73497+00:00
-- url     : https://prove2.me/theorems/1291dde9-ab95-5837-96a8-f8a72c79329e
-- title:
--   T: is Abelian Scheme generic Fibre injective domain map
-- statement:
--   The T construction uses the is Abelian Scheme generic Fibre injective domain map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsAbelianSchemeGenericFibreInjectiveDomainMapStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsAbelianSchemeGenericFibreInjectiveDomainMapStatement.lean#L10-L11

import Mathlib
import Definitions.hex_64.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAbelianSchemeGenericFibreInjectiveDomainMap
import Definitions.hex_94.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SubsetSpanBy
import Definitions.hex_0e.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAbelianSchemeGenericFibreInjectiveDomainMapStatement
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef
open scoped CategoryTheory.Obj
open GlobalTheory.Desc
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isAbelianScheme_genericFibre_injective_domain_map : ∀ (R R' : Type) [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R'] (ρ : R →+* R'), Function.Injective ρ → ∀ (G : Over (Sp R)) [GrpObj G], IsAbelianScheme ((Over.pullback (jK R)).obj G) → IsAbelianScheme ((Over.pullback (jK R')).obj ((Over.pullback (spMap ρ)).obj G)) := by sorry

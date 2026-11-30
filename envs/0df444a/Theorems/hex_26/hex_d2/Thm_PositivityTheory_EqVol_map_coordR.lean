-- Prove2me | Theorems.hex_26.hex_d2.Thm_PositivityTheory_EqVol_map_coordR
-- name    : PositivityTheory.EqVol.map_coordR
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T11:17:25.811431+00:00
-- url     : https://prove2.me/theorems/26d27913-5fdd-57f5-81d1-48c4a31d4119
-- title:
--   Eq Vol: map coord R
-- statement:
--   The Eq Vol construction uses the map coord R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/EqualVolumeCompactOpens/ExistsDualBasis.lean#L144-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/EqualVolumeCompactOpens/ExistsDualBasis.lean#L144-L163

import Definitions.hex_07.hex_c1.Def_GroundTheory_GlobalFields_Adele_Compact
import Definitions.hex_20.hex_d0.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_DiagMulVecTmul
import Definitions.hex_9b.hex_32.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_ExistsDualBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.EqVol
open Matrix NumberField IsDedekindDomain GlobalTheory.CompanionTheory.Ar.Cmp
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {N : ℕ}
variable (l : (Fin N → E) →ₗ[F] F) (R : Type) [CommRing R] [Algebra F R]
variable {R}

theorem PositivityTheory.EqVol.map_coordR {S : Type} [CommRing S] [Algebra F S] (f : R →ₐ[F] S) (z : Fin N → R ⊗[F] E) :
    f (coordR l R z) = coordR l S fun i => Algebra.TensorProduct.map f (AlgHom.id F E) (z i) := by sorry

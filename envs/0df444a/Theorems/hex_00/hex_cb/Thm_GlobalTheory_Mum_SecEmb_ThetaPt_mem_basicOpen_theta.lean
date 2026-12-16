-- Prove2me | Theorems.hex_00.hex_cb.Thm_GlobalTheory_Mum_SecEmb_ThetaPt_mem_basicOpen_theta
-- name    : GlobalTheory.Mum.SecEmb.ThetaPt.mem_basicOpen_theta
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T07:27:36.859702+00:00
-- url     : https://prove2.me/theorems/00cbb6fe-581a-56e2-b0b1-0f7962f87acc
-- title:
--   Theta Pt: mem basic Open theta
-- statement:
--   The Theta Pt construction uses the mem basic Open theta property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsClosedFibrePt.lean#L98-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsClosedFibrePt.lean#L98-L157

import Mathlib
import Definitions.hex_9b.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ISupNonzeroLocusEmbH
import Definitions.hex_20.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToProjSecPullOfSval
import Definitions.hex_e0.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppTopBijectiveAndSurjectiveNormalDomain
import Definitions.hex_19.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsClosedFibrePt
import Theorems.hex_35.hex_9f.Thm_GlobalTheory_AmpleSpan_IsRatio_basicOpen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
noncomputable section
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.SecEmb GlobalTheory.Mum.SecEmb.ThetaPt

theorem GlobalTheory.Mum.SecEmb.ThetaPt.mem_basicOpen_theta : ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R], Base R → ∀ (M : Modif R) (G : Over M.S) [GrpObj G],
    IsSemiAbelian G → ∀ (B L : LB G.left), B.IsLB → L.IsLB → ∀ (N : ℕ) (s : Fin (N + 1) → B.Sec) (θ : L.Sec)
    (Y : Over (Sp (ResidueField R))) [GrpObj Y], Smooth Y.hom → ∀ (j : Y.left ⟶ PSpace R N),
    j ≫ PSpace.str R N = Y.hom ≫ spMap (residue R) → IsImmersion j → ∀ (O : Y.left.Opens),
    GlobalTheory.Mum.SecEmb.TraitRed M G s θ Y j O →
    ∀ (g : (GlobalTheory.Mum.SecEmb.embH s).toScheme) (y : Y.left), y ∈ O →
    M.π (G.hom ((GlobalTheory.Mum.SecEmb.embH s).ι g)) = closedPoint R → GlobalTheory.Mum.SecEmb.embF (G.hom ≫ M.π) s g = j y →
    ∃ i : L.ι, (GlobalTheory.Mum.SecEmb.embH s).ι g ∈ G.left.basicOpen (θ.f i) := by sorry

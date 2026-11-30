-- Prove2me | Theorems.hex_41.hex_74.Thm_GlobalTheory_Cris_ChernExists_evU_iso
-- name    : GlobalTheory.Cris.ChernExists.evU_iso
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T22:35:58.565712+00:00
-- url     : https://prove2.me/theorems/41743ead-5eb6-554b-b196-2d5a6559cb00
-- title:
--   Chern Exists: ev U iso
-- statement:
--   The Chern Exists construction uses the ev U iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsChernExistsUniqueAndIso.lean#L163-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsChernExistsUniqueAndIso.lean#L163-L183

import Mathlib
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_36.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystallineH2SmallCoverBijectiveStatement
import Definitions.hex_37.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DpExpEqSumRangeOfVanish
import Definitions.hex_e8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedPowerFiltration
import Definitions.hex_22.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsChernExistsUniqueAndIso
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
open CategoryTheory AlgebraicGeometry DividedPowers ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham
open GlobalTheory GlobalTheory.Cris GlobalTheory.Cris.ChernExists
variable {R : Type} [CommRing R] {I : Ideal R} {γ : DividedPowers I} {X : Scheme.{0}} {s : X ⟶ Sp R}
universe v u
variable {C : Type u} [Category.{v} C] (G : C ⥤ Thick γ s)

theorem GlobalTheory.Cris.ChernExists.evU_iso {B : Type} [CommRing B] (x : Sp B ⟶ X) {L M : LB X} {w : LB.Iso L M} (hw : w.IsGen)
    {i j : L.ι} {k l : M.ι} (hi : ⊤ ≤ x ⁻¹ᵁ L.U i) (hj : ⊤ ≤ x ⁻¹ᵁ L.U j)
    (hk : ⊤ ≤ x ⁻¹ᵁ M.U k) (hl : ⊤ ≤ x ⁻¹ᵁ M.U l) :
    evU x (M.U k ⊓ M.U l) (le_inf hk hl) (M.g k l) * evU x (M.U l ⊓ L.U j) (le_inf hl hj) (w.s (l, j)) =
      evU x (M.U k ⊓ L.U i) (le_inf hk hi) (w.s (k, i)) *
        evU x (L.U i ⊓ L.U j) (le_inf hi hj) (L.g i j) := by sorry

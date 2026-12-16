-- Prove2me | Theorems.hex_15.hex_b6.Thm_GlobalTheory_SiegDescend_exists_torsion_descend
-- name    : GlobalTheory.SiegDescend.exists_torsion_descend
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T11:38:40.973489+00:00
-- url     : https://prove2.me/theorems/15b6ea1d-3726-538e-afd2-42d80aee115d
-- title:
--   Sieg Descend: exists torsion descend
-- statement:
--   The Sieg Descend construction uses the exists torsion descend property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFibrePointPolarized.lean#L70-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFibrePointPolarized.lean#L70-L83

import Mathlib
import Definitions.hex_7b.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OfRingHom
import Definitions.hex_c1.hex_95.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelObjectPullbackExistsAndPrincipal
import Definitions.hex_55.hex_14.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PrincipalOfFieldExtension
import Definitions.hex_62.hex_24.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSiegelObjectOfDescendedData
import Definitions.hex_f5.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelPullbackIdCompCancel
import Definitions.hex_58.hex_61.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelStructurePullback
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_c8.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFibrePointPolarized
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk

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
open CategoryTheory AlgebraicGeometry Limits NumberField IsLocalRing
open MonoidalCategory CartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.BdDim GlobalTheory.SiegelTor GlobalTheory.ZM GlobalTheory.CM GlobalTheory.Models
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.SiegDescend
open MonObj

theorem GlobalTheory.SiegDescend.exists_torsion_descend (hL : Out.Laws) {K k : Type} [Field K] [IsAlgClosed K] [Field k] [IsAlgClosed k]
    (P : Out.PolAV (Sp K)) (t : Sp k ⟶ Sp K) [Epi t] {n : ℕ} (hn : 1 ≤ n) (hK : (n : K) ≠ 0) (hk : (n : k) ≠ 0)
    (x : Over.mk t ⟶ P.A) (hx : x ^ n = 1) : ∃ x₀ : Over.mk (𝟙 (Sp K)) ⟶ P.A, x.left = t ≫ x₀.left := by sorry

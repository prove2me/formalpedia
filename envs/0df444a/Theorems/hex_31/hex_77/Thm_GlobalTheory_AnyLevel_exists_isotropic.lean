-- Prove2me | Theorems.hex_31.hex_77.Thm_GlobalTheory_AnyLevel_exists_isotropic
-- name    : GlobalTheory.AnyLevel.exists_isotropic
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-05T20:49:35.045566+00:00
-- url     : https://prove2.me/theorems/31776287-973f-5924-8db6-dd6e90be0344
-- title:
--   Any Level: exists isotropic
-- statement:
--   The Any Level construction uses the exists isotropic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SplitLatOfOneOne.lean#L15-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SplitLatOfOneOne.lean#L15-L45

import Mathlib
import Definitions.hex_54.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_PermutesRefl
import Definitions.hex_da.hex_a3.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnFree
import Definitions.hex_74.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsSplitLatticeDatumEverySignature
import Definitions.hex_ce.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_HermitianLatticeSignatureSplitOfIndefinite
import Definitions.hex_03.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitLatOfOneOne
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompRat GlobalTheory.HermModel GlobalTheory.SplitGenus
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.AnyLevel
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} {H : Host E}

theorem GlobalTheory.AnyLevel.exists_isotropic (h1 : ∃ D₁ : Datum H, D₁.p = 1 ∧ D₁.q = 0) (D₀ : Datum H) (hp : D₀.p = 1) (hq : D₀.q = 1)
    (G : Matrix (Fin r) (Fin r) E) (φ₀ : D₀.La →ₗ[𝓞 E] (Fin r → E))
    (hM : Function.Injective φ₀ ∧ Submodule.span E (Set.range φ₀) = ⊤ ∧ (∀ a b, FD.cc (G a b) = G b a) ∧ G.det ≠ 0 ∧
      ∀ x y, ((D₀.EF x y : ℤ) : ℚ) = Algebra.trace ℚ E ((H.rt : E) * FD.herm G (φ₀ x) (φ₀ y))) :
    ∃ z : Fin r → E, z ≠ 0 ∧ FD.herm G z z = 0 := by sorry

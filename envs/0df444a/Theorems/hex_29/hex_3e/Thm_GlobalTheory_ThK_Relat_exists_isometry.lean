-- Prove2me | Theorems.hex_29.hex_3e.Thm_GlobalTheory_ThK_Relat_exists_isometry
-- name    : GlobalTheory.ThK.Relat.exists_isometry
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:24:30.040014+00:00
-- url     : https://prove2.me/theorems/293e4e6b-d3b2-5cc9-84ff-88cd1fc24a00
-- title:
--   Relat: exists isometry
-- statement:
--   The Relat construction uses the exists isometry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsotropicPlaneComplementIdeal.lean#L82-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsotropicPlaneComplementIdeal.lean#L82-L154

import Mathlib
import Definitions.hex_51.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemThInt
import Definitions.hex_13.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewHermitianSelfDualLatticeHyperbolicPlaneSplit
import Definitions.hex_f4.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinitePlaceVacuumAnyDarbouxCoordinates
import Definitions.hex_fd.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotropicPlaneComplementIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.FlagCT GlobalTheory.ThK.FlagPar GlobalTheory.ThK.TowerInt
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Relat
open GlobalTheory.PlaneSkew
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.ThK.Relat.exists_isometry (hCM : IsCMExt F E σ) {n₁ : ℕ} {J : Matrix (Fin (n₁ + 2)) (Fin (n₁ + 2)) E}
    (hJ : ∀ i j, σ (J j i) = -J i j) {x y y' : Fin (n₁ + 2) → E} {ι : Matrix (Fin (n₁ + 2)) (Fin n₁) E} {c : E}
    (hxx : form σ J x x = 0) (hyy : form σ J y y = 0) (hxy : form σ J x y = 1)
    (horth : ∀ u, form σ J (ι *ᵥ u) x = 0 ∧ form σ J (ι *ᵥ u) y = 0)
    (hind : ∀ (s t : E) (u : Fin n₁ → E), s • x + ι *ᵥ u + t • y = 0 → s = 0 ∧ t = 0 ∧ u = 0)
    (hyy' : form σ J y' y' = 0) (hxy' : form σ J (c • x) y' = 1) :
    ∃ δ : Matrix (Fin (n₁ + 2)) (Fin (n₁ + 2)) E, Function.Bijective δ.mulVec ∧ δ *ᵥ x = c • x ∧ δ *ᵥ y = y' ∧
      ∀ a b, form σ J (δ *ᵥ a) (δ *ᵥ b) = form σ J a b := by sorry

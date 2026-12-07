-- Prove2me | Theorems.hex_30.hex_83.Thm_GlobalTheory_TwoPlanes_frame_spec
-- name    : GlobalTheory.TwoPlanes.frame_spec
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:22:51.866556+00:00
-- url     : https://prove2.me/theorems/3083c46c-126d-5a10-9b71-bc16443e194c
-- title:
--   Two Planes: frame spec
-- statement:
--   The Two Planes construction uses the frame spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlanesDoubleRestrictionModel.lean#L204-L267
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlanesDoubleRestrictionModel.lean#L204-L267

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_59.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixExtendByZeroAdd
import Definitions.hex_2e.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRationalDarbouxHermitianTensorAdeles
import Definitions.hex_9a.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticFormBaseChangeMatrix
import Definitions.hex_b6.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuadraticExtensionSymplecticCoordinates
import Definitions.hex_91.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlanesDoubleRestrictionModel
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.AdaptEv
noncomputable section
open GlobalTheory GlobalTheory.TwoPlanes
variable {F E : Type} [Field F] [Field E] [Algebra F E] {n m : ℕ}

theorem GlobalTheory.TwoPlanes.frame_spec (σ : E →ₐ[F] E) (hσ : ∀ a, σ (σ a) = a) (ε : E) (hε : ε * ε = 1) (J : Matrix (Fin n) (Fin n) E)
    (hJ : ∀ i j, σ (J j i) = ε * J i j) (hdet : J.det ≠ 0) (hn : n = m + 2) (x y : Fin n → E)
    (ι : Matrix (Fin n) (Fin m) E) (J₁ : Matrix (Fin m) (Fin m) E) (hxx : form σ J x x = 0) (hyy : form σ J y y = 0)
    (hxy : form σ J x y = 1) (horth : ∀ u, form σ J (ι *ᵥ u) x = 0 ∧ form σ J (ι *ᵥ u) y = 0)
    (hgram : ιᵀ * J * ι.map σ = J₁) (hspan : ∀ v, ∃ (s t : E) (u : Fin m → E), v = s • x + ι *ᵥ u + t • y) :
    ∃ Q : Matrix (Ix m) (Fin n) E, frame x y ι * Q = 1 ∧ Q * frame x y ι = 1 ∧ (frame x y ι)ᵀ * J * (frame x y ι).map σ = gramM ε J₁ ∧
      (gramM ε J₁).det ≠ 0 ∧ J₁.det ≠ 0 ∧ (∀ i j, σ (gramM ε J₁ j i) = ε * gramM ε J₁ i j) := by sorry

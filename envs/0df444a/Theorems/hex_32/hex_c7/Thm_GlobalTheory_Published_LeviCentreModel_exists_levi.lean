-- Prove2me | Theorems.hex_32.hex_c7.Thm_GlobalTheory_Published_LeviCentreModel_exists_levi
-- name    : GlobalTheory.Published.LeviCentreModel.exists_levi
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:49:16.877597+00:00
-- url     : https://prove2.me/theorems/32c79d33-6449-5eed-b67c-164c93e16cff
-- title:
--   Levi Centre Model: exists levi
-- statement:
--   The Levi Centre Model construction uses the exists levi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/ExistsInhabitant.lean#L126-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/ExistsInhabitant.lean#L126-L183

import Mathlib
import Definitions.hex_ea.hex_d0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LeviCentreFiniteUnitary_d04836d40ee313eb
import Definitions.hex_8f.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsNotIsConstTerm
import Definitions.hex_6f.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsValEq
import Definitions.hex_93.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsLevi
import Definitions.hex_24.hex_94.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsInhabitant_47cb655a117960e3
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_34.hex_86.Thm_GlobalTheory_LeviTorus_exists_levi
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_e9.hex_58.Thm_GlobalTheory_RealIwasawa_exists_levi
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.LeviCentreModel
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open Matrix GlobalTheory.LeviUnitary

theorem GlobalTheory.Published.LeviCentreModel.exists_levi (hcm : IsCMExt F E σ) {d d₁ : ℕ} {W : Spc F E d} {W₁ : Spc F E d₁} {H' : Plane E d d₁}
    (hsk : ∀ i j, σ (W.J j i) = -W.J i j)
    (horth : ∀ u, form σ W.J (H'.ι *ᵥ u) H'.x = 0 ∧ form σ W.J (H'.ι *ᵥ u) H'.y = 0)
    (hgram : H'.ιᵀ * W.J * H'.ι.map σ = W₁.J) (hd : W₁.J.det ≠ 0) (h₁ : UA σ W₁.J) :
    ∃ m : UA σ W.J, IsLevi (W₁ := W₁) H' 1 h₁ m := by sorry

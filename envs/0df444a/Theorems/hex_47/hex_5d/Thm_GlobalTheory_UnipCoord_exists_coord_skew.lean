-- Prove2me | Theorems.hex_47.hex_5d.Thm_GlobalTheory_UnipCoord_exists_coord_skew
-- name    : GlobalTheory.UnipCoord.exists_coord_skew
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:14:36.590492+00:00
-- url     : https://prove2.me/theorems/475d0a00-1d68-5c76-86e0-fd0985a7a0b8
-- title:
--   Unip Coord: exists coord skew
-- statement:
--   The Unip Coord construction uses the exists coord skew property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeisenbergUnipotentCoordinates.lean#L115-L248
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeisenbergUnipotentCoordinates.lean#L115-L248

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_3c.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicGroupTopology
import Definitions.hex_07.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFundamentalDomainClosure
import Definitions.hex_b8.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPairDecomposition
import Definitions.hex_2d.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentFundamentalDomainExists
import Definitions.hex_c2.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergUnipotentCoordinates
import Theorems.hex_70.hex_69.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_norm
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.UnipMass
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.UnipCoord
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} {d d₁ : ℕ} {W : Spc F E d} {H' : Plane E d d₁}

theorem GlobalTheory.UnipCoord.exists_coord_skew (hcm : IsCMExt F E σ) (h : Hyp σ W H') (hd : d = d₁ + 2) (hxx : form σ W.J H'.x H'.x = 0)
    (hyy : form σ W.J H'.y H'.y = 0) (hxy : form σ W.J H'.x H'.y = 1)
    (horth : ∀ u, form σ W.J (H'.ι *ᵥ u) H'.x = 0 ∧ form σ W.J (H'.ι *ᵥ u) H'.y = 0)
    (hspan : ∀ v : Fin d → E, ∃ (s t : E) (u : Fin d₁ → E), v = s • H'.x + H'.ι *ᵥ u + t • H'.y) :
    ∃ (Φ : unip σ W H' ≃ₜ (Fin d₁ → AE F E) × AF F) (β : (Fin d₁ → AE F E) → (Fin d₁ → AE F E) → AF F),
      Continuous (Function.uncurry β) ∧
      (∀ u v, Φ (u * v) = ((Φ u).1 + (Φ v).1, (Φ u).2 + (Φ v).2 + β (Φ u).1 (Φ v).1)) ∧
      ∀ (t : AE F E) (m : UA σ W.J), mat m *ᵥ incV F H'.x = cA σ t • incV F H'.x → mat m * incM F H'.ι = incM F H'.ι →
        ∀ u : unip σ W H', ∃ h : m * u.1 * m⁻¹ ∈ unip σ W H',
          Φ ⟨m * u.1 * m⁻¹, h⟩ = (cA σ t • (Φ u).1, Algebra.norm (AF F) t * (Φ u).2) := by sorry

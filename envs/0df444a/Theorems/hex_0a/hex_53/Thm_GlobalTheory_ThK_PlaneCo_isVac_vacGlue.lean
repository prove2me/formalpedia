-- Prove2me | Theorems.hex_0a.hex_53.Thm_GlobalTheory_ThK_PlaneCo_isVac_vacGlue
-- name    : GlobalTheory.ThK.PlaneCo.isVac_vacGlue
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T10:45:02.684429+00:00
-- url     : https://prove2.me/theorems/0a5388e8-fd52-58f1-b1c1-efaf71afe47f
-- title:
--   Plane Co: is Vac vac Glue
-- statement:
--   The Plane Co construction uses the is Vac vac Glue property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GlueZeroEqExtZero.lean#L15-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GlueZeroEqExtZero.lean#L15-L85

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_90.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacGlueIndicator
import Definitions.hex_ac.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSchwartzNe
import Definitions.hex_53.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsVacBox
import Definitions.hex_60.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAddCharSymplecticLocalLatticeEqOne
import Definitions.hex_eb.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaneTransformRationalPointsStatement
import Definitions.hex_e9.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeInvariantPlaneTransformStatement
import Definitions.hex_f3.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceOneLatticePlaneTransformStatement
import Definitions.hex_fc.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlueZeroEqExtZero
import Theorems.hex_2a.hex_a7.Thm_Formalism_IndefR_FWT_KapIs_eq
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_35.hex_54.Thm_GlobalTheory_Cartier_SecMaps_eq
import Theorems.hex_e2.hex_f1.Thm_GlobalTheory_OddRank_vac
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.PlaneCo

theorem GlobalTheory.ThK.PlaneCo.isVac_vacGlue : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E)
    {n d n₁ d₁ r s r' s' i₀ i₁ j₀ j₁ : ℕ} (X : Spc F E n) (W : Spc F E d) (X₁ : Spc F E n₁) (W₁ : Spc F E d₁)
    (H : Plane E n n₁) (H' : Plane E d d₁) (M₁ : Model σ X₁ W₁), B.IsGood σ → X.IsHerm σ B r s → W.IsSkew σ B r' s' →
    H.IsAdapted σ B X X₁ j₀ j₁ → H'.IsAdapted σ B W W₁ i₀ i₁ → M₁.IsGood B.ψ →
    ∀ (eq : Fin n × Fin d ≃ Kc F E d₁ n₁ ⊕ Fin n₁ × Fin d₁)
      (T : Matrix (Fin n) (Fin d) (AE F E) ≃ₗ[AF F] ((Kc F E d₁ n₁ → AF F) × (Kc F E d₁ n₁ → AF F)) × Matrix (Fin n₁) (Fin d₁) (AE F E))
      (hT : ∀ u, T u = planeT σ X W H H' u)
      (hf : ∀ w w', symp (cA σ) (-1) (incM F X.J) (incM F W.J) w w' =
        (T w).1.1 ⬝ᵥ (T w').1.2 - (T w').1.1 ⬝ᵥ (T w).1.2 + symp (cA σ) (-1) (incM F X₁.J) (incM F W₁.J) (T w).2 (T w').2)
      (μ : Measure (UA σ X.J)) (D : Set (UA σ X.J)) (v : Pl F),
      Model.IsVac (Model.mk (glueDarboux M₁.co eq T hf) (fun v => vacGlue eq (vacS σ X W H H' v) (M₁.vac v)) μ D) B.ψ v
        (vacGlue eq (vacS σ X W H H' v) (M₁.vac v)) := by sorry

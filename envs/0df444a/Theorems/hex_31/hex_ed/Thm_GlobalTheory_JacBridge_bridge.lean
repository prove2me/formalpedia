-- Prove2me | Theorems.hex_31.hex_ed.Thm_GlobalTheory_JacBridge_bridge
-- name    : GlobalTheory.JacBridge.bridge
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T06:47:27.708025+00:00
-- url     : https://prove2.me/theorems/31edb601-2325-5a32-885b-63110feb434d
-- title:
--   Jac Bridge: bridge
-- statement:
--   The Jac Bridge construction uses the bridge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TripleLocalGoodPlaceIntertwiner.lean#L72-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TripleLocalGoodPlaceIntertwiner.lean#L72-L195

import Mathlib
import Definitions.hex_96.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogAbsEEqZero
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Definitions.hex_30.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagFirstApply
import Definitions.hex_fa.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptQ
import Definitions.hex_e2.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearBarGoodPlaceStatement
import Definitions.hex_cf.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatLocalApproximationStatement
import Definitions.hex_1a.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterAtUniformizerNotRootOfUnityStatement
import Definitions.hex_9d.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitDetOfCartan
import Definitions.hex_a9.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalIdeleComponentsAtPlaceStatement
import Definitions.hex_60.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalLinearFunctionalTripleAtGoodPlace
import Definitions.hex_f9.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalFunctionalTripleTranslateEquivariant
import Definitions.hex_12.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneLocalIdeleCharacterCompatStatement
import Definitions.hex_bf.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalFunctionalTripleSchwartzEvaluationStatement
import Definitions.hex_12.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleLocalGoodPlaceIntertwiner
import Theorems.hex_e7.hex_2a.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_bridge
import Theorems.hex_37.hex_99.Thm_Formalism_L2_SG_Pf_unitaryCongruence_SB
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.JacBridge
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.FullRankCoinv
set_option maxHeartbeats 1000000

theorem GlobalTheory.JacBridge.bridge : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (a a' : ℕ) (G : Geo σ a a') (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W), IsTriple B G X om om' → ∀ (d₁ : ℕ) (W₁ : Spc F E d₁) (H' : Plane E (a + a') d₁) (i₀ i₁ : ℕ), H'.IsAdapted σ B G.W W₁ i₀ i₁ → ∀ v, X.Good v → ∀ w : HeightOneSpectrum (𝓞 E), w.under (𝓞 F) = v →
  ∃ (ι : ((Fin a' × Fin (a + a') → Fv F v) → ℂ) →ₗ[ℂ] (Matrix (Fin a') (Fin (a + a')) (Fv F v) → ℂ)) (ν₀ : (Fv F v)ˣ →* ℂˣ) (e : (w.adicCompletion E)ˣ → (Fv F v)ˣ),
    GlobalTheory.SmGL.IsSmoothChar ν₀ ∧ GlobalTheory.SmGL.IsUnitaryChar ν₀ ∧
    Set.BijOn ι (SB (Fin a' × Fin (a + a') → Fv F v) : Set _) (SB (Matrix (Fin a') (Fin (a + a')) (Fv F v)) : Set _) ∧
    (∀ Ψ ∈ SB (Matrix (Fin a') (Fin (a + a')) (Fv F v)), ∃ Ψ₀ ∈ GlobalTheory.FullRankCoinv.fullRk (Fv F v) a' (a + a'),
      Ψ - Ψ₀ ∈ Submodule.span ℂ {z | ∃ (g : GL (Fin a') (Fv F v)) (Ψ' : Matrix (Fin a') (Fin (a + a')) (Fv F v) → ℂ),
        Ψ' ∈ SB (Matrix (Fin a') (Fin (a + a')) (Fv F v)) ∧ z = GlobalTheory.FullRankCoinv.lact ν₀ g Ψ' - Ψ'}) ∧
    (∀ g₀ : GL (Fin a') (Fv F v), ∃ g ∈ UAt σ G.V' (evFin F v), ∀ φ ∈ SB (Fin a' × Fin (a + a') → Fv F v),
      ∃ φ₁ ∈ SB (Fin a' × Fin (a + a') → Fv F v), Acts (evFin F v) (om' (g, 1)) φ φ₁ ∧ ι φ₁ = GlobalTheory.FullRankCoinv.lact ν₀ g₀ (ι φ)) ∧
    (∀ u₀ : GL (Fin (a + a')) (Fv F v), GlobalTheory.JacBlock₂.IsUnipStd u₀ → ∃ n ∈ unip σ G.W H', n ∈ UAt σ G.W (evFin F v) ∧
      ∀ φ ∈ SB (Fin a' × Fin (a + a') → Fv F v), ∃ φ₁ ∈ SB (Fin a' × Fin (a + a') → Fv F v),
        Acts (evFin F v) (om' (1, n)) φ φ₁ ∧ ι φ₁ = fun Y => ι φ (Y * u₀.1)) ∧
    (∀ (x : (w.adicCompletion E)ˣ) (m : UA σ G.W.J), IsLevi (W₁ := W₁) H' (locIdele F w x) 1 m →
      ∀ φ ∈ SB (Fin a' × Fin (a + a') → Fv F v), ∀ φ₁ ∈ SB (Fin a' × Fin (a + a') → Fv F v), Acts (evFin F v) (om' (1, m)) φ φ₁ →
        ι φ₁ = ((GlobalTheory.CtTyp.twAbs X.α ((a' : ℝ) / 2) (locIdele F w x) : ℂˣ) : ℂ) • fun Y => ι φ (Y * (GlobalTheory.JacBlock₂.diagFirst (e x)).1)) ∧
    ∀ x : (w.adicCompletion E)ˣ, ((GlobalTheory.CtTyp.twAbs X.α ((a' : ℝ) / 2) (locIdele F w x) : ℂˣ) : ℂ) * (((ν₀ (e x))⁻¹ : ℂˣ) : ℂ) *
        GlobalTheory.SplitFlip.apow (e x) ((((a + a' : ℕ) : ℂ) - 2 * (a' : ℂ)) / 2) = ((GlobalTheory.CtTyp.twAbs X.β ((a : ℝ) / 2) (locIdele F w x) : ℂˣ) : ℂ) := by sorry

-- Prove2me | Theorems.hex_26.hex_0c.Thm_GlobalTheory_FlatCM_HomLat_exists_selfDual_lieSpan
-- name    : GlobalTheory.FlatCM.HomLat.exists_selfDual_lieSpan
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T12:55:52.068464+00:00
-- url     : https://prove2.me/theorems/260cccef-55e2-5f97-8fb6-8c117770b937
-- title:
--   Hom Lat: exists self Dual lie Span
-- statement:
--   The Hom Lat construction uses the exists self Dual lie Span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSelfDualLatticeCmHomomorphismsDefinite.lean#L15-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSelfDualLatticeCmHomomorphismsDefinite.lean#L15-L50

import Mathlib
import Definitions.hex_46.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLinearHomProd
import Definitions.hex_19.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmLinearHomCoordinateLatticeFgStatement
import Definitions.hex_b5.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmHomGramFormIntegralCoordinateLatticeStatement
import Definitions.hex_ef.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemCmCoordinateLatticeOfIntegralGramPairingStatement
import Definitions.hex_42.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumSmulDifferentialMemEigenLatticeStatement
import Definitions.hex_ec.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieEigenLatticeLeSpanCmHomImagesStatement
import Definitions.hex_74.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSelfDualLatticeCmHomomorphismsDefinite
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_92.hex_44.Thm_GlobalTheory_CompHt_PointOver_act
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.FlatCM GlobalTheory.FlatCM.HomLat

theorem GlobalTheory.FlatCM.HomLat.exists_selfDual_lieSpan : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E),
    GlobalTheory.IndefiniteRowSideFullHecke.EigenvectorLieDegree.IsHostField H → ∀ (K : Type) [Field K] [NumberField K] (ρ : 𝓞 K) (σ₁ : K →+* ℂ) (p : ℕ)
    (X : GlobalTheory.CM.CMObj H K ρ σ₁ p 0) (gP : Matrix (Fin p) (Fin p) (𝓞 E)) (gQ : Matrix (Fin 0) (Fin 0) (𝓞 E)),
    GlobalTheory.FlatCM.IsGram X gP gQ →
    ∃ Λ : Submodule (𝓞 E) (Fin p → E), Λ.FG ∧ (∀ x : Fin p → 𝓞 E, (fun a => (x a : E)) ∈ Λ) ∧
      (∀ barE : E →+* E, (∀ x : 𝓞 E, barE x = ((H.bar x : 𝓞 E) : E)) →
        ∀ d : Fin p → E, d ∈ Λ ↔ ∀ c ∈ Λ, ∃ y : 𝓞 E, (y : E) = ∑ a, ∑ b, c a * (gP a b : E) * barE (d b)) ∧
      ∀ (FP : GlobalTheory.CM.GenFib (X.A true).pol) (FB : GlobalTheory.CM.GenFib X.B.pol)
        (MP : Fin p → ((Fin FP.P₀.g → K) →ₗ[K] (Fin FB.P₀.g → K))),
        (∀ a, FP.IsDiffOf FB (GlobalTheory.FlatCM.phiP X a) (MP a)) →
        ∀ τ : 𝓞 E →+* 𝓞 K, τ H.rt = ρ → ∀ τE : E →+* K, (∀ x : 𝓞 E, τE x = ((τ x : 𝓞 K) : K)) →
          FB.eigLat X.B.t.act τ = Submodule.span (𝓞 K)
            {w | ∃ c ∈ Λ, ∃ e ∈ FP.eigLat (X.A true).t.act τ, w = ∑ a, τE (c a) • MP a e} := by sorry

-- Prove2me | Theorems.hex_31.hex_f8.Thm_GlobalTheory_CompanionTheory_ThTot_Orb_gen_maj
-- name    : GlobalTheory.CompanionTheory.ThTot.Orb.gen_maj
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T06:45:45.628725+00:00
-- url     : https://prove2.me/theorems/31f8675e-1d52-531f-b5f1-1cbed20b77fd
-- title:
--   Orb: gen maj
-- statement:
--   The Orb construction uses the gen maj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OrbitMajorant.lean#L152-L223
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OrbitMajorant.lean#L152-L223

import Mathlib
import Definitions.hex_c7.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FockTranslateSchwartzMajorant
import Definitions.hex_64.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TraceConjTransposeMulSelf
import Definitions.hex_3d.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HypsSatisfiable
import Definitions.hex_a9.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_GaussianIsSchwartzFunction
import Definitions.hex_19.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsClopenCompactNbhdZero
import Definitions.hex_5a.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralNormSqEqToL2
import Definitions.hex_1b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LatHatOpenAndContinuous
import Definitions.hex_d0.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrbitMajorant
import Theorems.hex_37.hex_99.Thm_Formalism_L2_SG_Pf_unitaryCongruence_SB
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn GlobalTheory.CompanionTheory.ThTot
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ThTot GlobalTheory.CompanionTheory.ThTot.Orb
variable {D : D7}

theorem GlobalTheory.CompanionTheory.ThTot.Orb.gen_maj (θ : InfFam D) (hθ : IsInfFam θ) {n : ℕ} (l : D.what₂.Tau → ℝ) (hl : ∀ τ, l τ ≠ 0)
    (q : MvPolynomial (D.what₂.Tau × Fin (V1 D).rank × Fin n × Bool) ℂ)
    (g : (Fin (V1 D).rank → Fin n → Af D.host.F ⊗[D.host.F] D.host.E) → ℂ)
    (hg : g ∈ GlobalTheory.WeilM.SB (Fin (V1 D).rank → Fin n → Af D.host.F ⊗[D.host.F] D.host.E))
    (A₂ : Set (Mx D n n)) (hA₂ : IsCompact A₂) :
    ∃ M ∈ schwartzA θ (V1 D).rank n, (∀ y, 0 ≤ (M y).re ∧ (M y).im = 0) ∧
      ∀ a : GL (Fin n) (AE D), (a⁻¹).1 ∈ A₂ → ∀ y : Mx D (V1 D).rank n,
        ‖evalPoly q (fun τ => compAt θ τ (mm y a.1)) *
          gauss (V1 D) l (fun _ => 1) (fun τ => compAt θ τ (mm y a.1)) *
          g (fun i j => finPart D ((mm y a.1) i j))‖ ≤ ‖M y‖ := by sorry

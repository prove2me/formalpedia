-- Prove2me | Theorems.hex_0e.hex_2d.Thm_GlobalTheory_ValSchur_avg_eq
-- name    : GlobalTheory.ValSchur.avg_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T09:24:05.392139+00:00
-- url     : https://prove2.me/theorems/0e2d0f6b-b13b-5e6c-ac7a-26d034e1f709
-- title:
--   Val Schur: avg eq
-- statement:
--   The Val Schur construction uses the avg eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/UnitOfUnitary.lean#L183-L285
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/UnitOfUnitary.lean#L183-L285

import Mathlib
import Definitions.hex_09.hex_4a.Def_Formalism_LocalToGlobal_HermitianForms_FramesLemmas
import Definitions.hex_8a.hex_cf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_ColDictValCPf
import Definitions.hex_ff.hex_28.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_RankConditionsOfLayerTwo
import Definitions.hex_80.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RieszEigenvectorSesquilinearFunctionSpace
import Definitions.hex_ed.hex_27.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TopLevExists
import Definitions.hex_59.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitOfUnitary
import Theorems.hex_5f.hex_33.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_det
import Theorems.hex_d8.hex_82.Thm_Formalism_L2_Forms_Frames_IsON_tr
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.L2.Forms Matrix MeasureTheory MvPolynomial
open Formalism.REAL (fockF)
open scoped ComplexOrder
open GlobalTheory GlobalTheory.ValSchur
variable {ι : Type} [Fintype ι] {n : ℕ}
variable {G : ι → Matrix (Fin n) (Fin n) ℂ}
variable {lam : ι → DomWeight n} {ip ip' : (Frames G → ℂ) → (Frames G → ℂ) → ℂ}

theorem GlobalTheory.ValSchur.avg_eq (hG : ∀ τ, (G τ).PosDef) (lam : ι → DomWeight n) {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K] (ν : Measure K) [ν.IsHaarMeasure]
    (m : K → ι → Matrix (Fin n) (Fin n) ℂ) (hm : ∀ k τ, IsUnit (m k τ).det) (hc : ∀ τ, Continuous fun k => m k τ)
    (hmul : ∀ a b τ, m (a * b) τ = m a τ * m b τ)
    (hs : ∀ g : ι → Matrix (Fin n) (Fin n) ℂ, (∀ τ, (g τ)ᴴ * G τ * g τ = G τ) → ∃ k, ∀ τ, m k τ = g τ) (y : Frames G) :
    ∃ c : ℝ, 0 < c ∧ ∀ ip, IsFock G lam ip → IsSesq ip → ∀ f ∈ ValC G lam, ∀ g ∈ ValC G lam,
      ∫ k, g (Frames.tr (m k) (hm k) y) * star (f (Frames.tr (m k) (hm k) y)) ∂ν = (c : ℂ) * ip f g := by sorry

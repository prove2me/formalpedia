-- Prove2me | Theorems.hex_12.hex_c0.Thm_GlobalTheory_ValSchur_IsFock_swap
-- name    : GlobalTheory.ValSchur.IsFock.swap
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T05:49:53.374317+00:00
-- url     : https://prove2.me/theorems/12c00325-e395-5477-b7da-d799a5c78d44
-- title:
--   Is Fock: swap
-- statement:
--   The Is Fock construction uses the swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/UnitOfUnitary.lean#L129-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/UnitOfUnitary.lean#L129-L134

import Mathlib
import Definitions.hex_09.hex_4a.Def_Formalism_LocalToGlobal_HermitianForms_FramesLemmas
import Definitions.hex_8a.hex_cf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_ColDictValCPf
import Definitions.hex_ff.hex_28.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_RankConditionsOfLayerTwo
import Definitions.hex_80.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RieszEigenvectorSesquilinearFunctionSpace
import Definitions.hex_ed.hex_27.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TopLevExists
import Definitions.hex_59.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitOfUnitary
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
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

theorem GlobalTheory.ValSchur.IsFock.swap (hG : ∀ τ, (G τ).PosDef) (h : IsFock G lam ip) {f g : Frames G → ℂ}
    (hf : f ∈ ValC G lam) (hg : g ∈ ValC G lam) : ip g f = star (ip f g) := by sorry

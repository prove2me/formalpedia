-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.FX.chi_pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T20:02:09.02513+00:00
-- url     : https://prove2.me/submissions/540c43db-b8a9-4955-ac7f-ff00cf190f6c

import Definitions.hex_61.hex_23.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_StrictJoinCandidates_InertInSec
import Definitions.hex_b0.hex_40.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_ShuffleChoices_ValEqCard
import Definitions.hex_e5.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryLevelSubgroupProperties
import Definitions.hex_11.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalAlgebraHolds
import Definitions.hex_73.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MatchingTransferOf
import Definitions.hex_fd.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexNeZeroOfSubsetCpt
import Definitions.hex_57.hex_54.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_StrictJoinCandidates_IsHeckeFsum
import Theorems.hex_a6.hex_d6.Thm_PositivityTheory_Rg_BcB_F_FX_xi_lo
import Theorems.hex_b5.hex_3d.Thm_PositivityTheory_Rg_BcB_F_FX_xi_hi
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_22.hex_04.Thm_PositivityTheory_Rg_BcB_F_Choice_unit_power_eq_residue_power


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT PositivityTheory.Rg.BcB.F.F5 PositivityTheory.Rg.BcB.F.Tail PositivityTheory.Rg.Bc.ArchbcB.B
  PositivityTheory.Rg.BcB.F.Choice PositivityTheory.Rg.BcB.F.Eig
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.FX
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
namespace PositivityTheory.Rg.BcB.F.FX
theorem _root_.solution (w : Pl E) (β : Fin (n / 2) → ℂˣ) (x : Fin n → ℤ) (i : Fin (n / 2)) :
    chiN w (xiOf n β) (loE n i) ^ x (loE n i) * chiN w (xiOf n β) (hiE n i) ^ x (hiE n i) =
      uq w ^ (((n : ℤ) - 1 - 2 * ((i : ℕ) : ℤ)) * lOf x i) * β i ^ lOf x i := by
  have hi := i.isLt
  have r1 : rh n (loE n i : ℕ) = (n : ℤ) - 1 - 2 * ((i : ℕ) : ℤ) := rfl
  have r2 : rh n (hiE n i : ℕ) = -((n : ℤ) - 1 - 2 * ((i : ℕ) : ℤ)) := by
    show (n : ℤ) - 1 - 2 * (((n - 1 - i.val : ℕ)) : ℤ) = _
    omega
  have hl : lOf x i = x (loE n i) - x (hiE n i) := rfl
  unfold chiN
  rw [xi_lo, xi_hi, unit_power_eq_residue_power, unit_power_eq_residue_power, r1, r2, hl]
  change (β i * uq w ^ _) ^ _ * ((β i)⁻¹ * uq w ^ _) ^ _ = _
  set r : ℤ := (n : ℤ) - 1 - 2 * ((i : ℕ) : ℤ)
  set a := x (loE n i)
  set c := x (hiE n i)
  rw [mul_zpow, mul_zpow, _root_.inv_zpow', ← _root_.zpow_mul, ← _root_.zpow_mul,
    show r * (a - c) = r * a + -r * c by ring, show a - c = a + -c by ring, _root_.zpow_add, _root_.zpow_add]
  ac_rfl
end PositivityTheory.Rg.BcB.F.FX

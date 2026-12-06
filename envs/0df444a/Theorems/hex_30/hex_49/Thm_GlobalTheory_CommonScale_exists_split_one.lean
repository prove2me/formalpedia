-- Prove2me | Theorems.hex_30.hex_49.Thm_GlobalTheory_CommonScale_exists_split_one
-- name    : GlobalTheory.CommonScale.exists_split_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T18:53:05.283744+00:00
-- url     : https://prove2.me/theorems/30497b20-2779-567f-a808-e46abe43657e
-- title:
--   Common Scale: exists split one
-- statement:
--   The Common Scale construction uses the exists split one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsCommonScaleLatticePairsSplitPrime.lean#L35-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsCommonScaleLatticePairsSplitPrime.lean#L35-L50

import Mathlib
import Definitions.hex_93.hex_ca.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_FdOfCharts
import Definitions.hex_0b.hex_da.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceRepresentativesLaw
import Definitions.hex_24.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NatCastMemOfPlace
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
import Definitions.hex_b1.hex_8b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_RepComb
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_d5.hex_7f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PeriodLatticeFinitelyGenerated
import Definitions.hex_0d.hex_85.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_SelfDualComap
import Definitions.hex_3b.hex_59.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsCommonScaleLatticePairsSplitPrime
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.L2.Ker Formalism.L2.PairingIndexBounds.F GlobalTheory.TwU TensorProduct
open Formalism.L2.Th1.H Formalism.L2.KerInert.RepComb
noncomputable section
open GlobalTheory GlobalTheory.CommonScale

theorem GlobalTheory.CommonScale.exists_split_one {R : Type} [CommRing R] {κ : Type} (P : Ideal R) (hP : P.IsMaximal) (c : R) (hc : c ∉ P)
    (S : Finset κ) (f g : κ → Ideal R) (hf : ∀ q ∈ S, (f q).IsMaximal ∧ P ≠ f q)
    (hg : ∀ q ∈ S, (g q).IsMaximal ∧ P ≠ g q) (M : ℕ) :
    ∃ x ∈ P ^ M, ∃ j : R, x + j = 1 ∧ j ∈ Ideal.span {c} ∧ (∀ q ∈ S, j ∈ f q) ∧ (∀ q ∈ S, j ∈ g q) := by sorry

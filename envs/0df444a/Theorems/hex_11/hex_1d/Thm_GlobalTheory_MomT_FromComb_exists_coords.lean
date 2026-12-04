-- Prove2me | Theorems.hex_11.hex_1d.Thm_GlobalTheory_MomT_FromComb_exists_coords
-- name    : GlobalTheory.MomT.FromComb.exists_coords
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T21:07:36.283552+00:00
-- url     : https://prove2.me/theorems/111d1819-53e1-5767-877a-9e42e1c63a0e
-- title:
--   From Comb: exists coords
-- statement:
--   The From Comb construction uses the exists coords property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/TranslateMomentsAllOfJetMomR.lean#L132-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/TranslateMomentsAllOfJetMomR.lean#L132-L167

import Mathlib
import Definitions.hex_83.hex_14.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_JetMomEquiv
import Definitions.hex_03.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_VacuumEntireAndNormalizedJetsAlgebraic
import Definitions.hex_c1.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TranslateMomentsAll
import Definitions.hex_69.hex_79.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WopAddLattice
import Definitions.hex_95.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsCoprimeMulIntegral
import Definitions.hex_ad.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsRatNear
import Definitions.hex_64.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsContinuousCharacter
import Definitions.hex_e4.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_AlgEntireTranslate
import Definitions.hex_63.hex_77.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsTraceOne
import Definitions.hex_3f.hex_26.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_MomentCombSplitting
import Definitions.hex_47.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TranslateMomentsAllOfJetMomR
import Theorems.hex_50.hex_f6.Thm_Formalism_DivisionValues_StepBAux_exists_coords
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_59.hex_67.Thm_GlobalTheory_RationalOfReal_exists_coords
import Theorems.hex_21.hex_c6.Thm_GlobalTheory_ThetaAlgebraic_exists_coords

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.ParabolicPointMembership GlobalTheory.PlaceComponents GlobalTheory.QuadSubfield
open Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
open GlobalTheory GlobalTheory.MomT GlobalTheory.MomT.FromComb
variable {D : D7} {p : ℕ} [Fact p.Prime] (lam : Qbar →+* ℂ_[p])
variable {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} {N N' : ℕ} {L : Submodule (𝓞 D.host.E) (Fin N → D.host.E)}
  {L' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E)}

theorem GlobalTheory.MomT.FromComb.exists_coords {r : ℕ} {b : Fin r → Matrix (Fin N') (Fin N) D.host.E} (hb : LocBasis D p (YYl D L L') b)
    {x : VC D N N'} (hx : x ∈ La D (tor0 D cc δ) L L') : ∃ s : ℕ, Nat.Coprime s p ∧ ∃ c : Fin r → 𝓞 D.host.K,
      (s : ℂ) • x = ∑ i, D.host.φ₀ ((c i : D.host.K) : D.host.E) • vecOf D cc δ (b i) := by sorry

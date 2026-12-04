-- Prove2me | solution 1 for GlobalTheory.LvT.StabOrder.not_dvd_card_stabilizer_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T10:21:27.126485+00:00
-- url     : https://prove2.me/submissions/8b035c8d-56d9-424a-a1b9-a834063d7dc2

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_e0.hex_ea.Def_Formalism_LocalToGlobal_Columns_DecorationStabilizerTrivialUnipotent
import Definitions.hex_9e.hex_25.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FormsStable
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_5f.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSmulOfDecoEq
import Definitions.hex_4b.hex_69.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NotDvdCardStabilizerForm
import Theorems.hex_a7.hex_57.Thm_Formalism_L2_Col_DecoSet_finite_stabilizer
import Theorems.hex_4a.hex_58.Thm_Formalism_L2_Col_DecoSet_prime_le_of_dvd_card
import Theorems.hex_6b.hex_91.Thm_Formalism_L2_Col_Fields_Ok_finrank_E
import Theorems.hex_32.hex_ec.Thm_Formalism_L2_Col_Sizes_T_big
import Theorems.hex_05.hex_42.Thm_Formalism_L2_Col_posStar_of_conj
import Theorems.hex_64.hex_69.Thm_Formalism_L2_Col_prime_le_of_dvd_card
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.StabOrder
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem.Col2
variable {F : Fields} {Pr : Primes F} {R : Ranks} {W : Wts F Pr.Word R} {a : ℝ}
variable {n : ℕ} {ST SG Q : Finset (HeightOneSpectrum (𝓞 F.E))}
namespace GlobalTheory.LvT.StabOrder
theorem _root_.solution (hF : F.Ok) (hS : Sizes Pr W a) (u : Pr.Word) (hT : (Pr.T u).Prime) (hn : n ≤ R.N R.m)
    (Λ : LevFam F.E F.K n SG) (d : DecoSet F.E n ST SG) : ¬ Pr.T u ∣ Nat.card (MulAction.stabilizer (FormG Λ) d) := fun hd => by
  haveI := DecoSet.finite_stabilizer (posStar_of_conj hF.conjE) d
  let φ : MulAction.stabilizer (FormG Λ) d →* MulAction.stabilizer (UF F.E n × GLG F.E n SG) d :=
    { toFun := fun g => ⟨FormG.incl Λ g.1, g.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hφ : Function.Injective φ := fun x y h => by
    have h1 : FormG.incl Λ x.1 = FormG.incl Λ y.1 := congrArg Subtype.val h
    have h2 := congrArg Prod.fst h1
    have h3 := congrArg Prod.snd h1
    exact Subtype.ext (Prod.ext h2 (Subtype.ext h3))
  have h1 := DecoSet.prime_le_of_dvd_card d _ le_rfl hT (hd.trans (Subgroup.card_dvd_of_injective φ hφ))
  rw [hF.finrank_E] at h1
  have h2 := hS.T_big u
  have h3 := Nat.mul_le_mul_left (2 * F.f) hn
  omega
end GlobalTheory.LvT.StabOrder

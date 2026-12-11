-- Prove2me | solution 1 for GlobalTheory.CplLev.levAt_of_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T16:49:45.556246+00:00
-- url     : https://prove2.me/submissions/5b684246-5a19-406e-81ff-9a814a320755

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_c1.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SmulCompSmul
import Definitions.hex_2e.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CongruentOneMemStepLevelLevelCharEqOne
import Definitions.hex_33.hex_39.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RationalApproximationsDifferByCongruentToOneStatement
import Definitions.hex_f1.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FieldIsoMatrixCongruenceAutomorphismCongruenceStatement
import Definitions.hex_9e.hex_23.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CoupledStepChartLevelAtBadPrimes
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_cd.hex_3c.Thm_GlobalTheory_TopStep_redV_redGL
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.Ker Formalism.L2.DIV GlobalTheory.TwU GlobalTheory.TwV
noncomputable section
open GlobalTheory GlobalTheory.CplLev
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col GlobalTheory.TopLaw
variable {X : Fields} {Pr : Primes X} {R : Ranks} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ} {mu : Tup X.F X.E X.K S}
  {cst : LocCst X (rowSG Pr sel mu)} {L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K))} {G : ChGlob X R.m} {m2 : ℕ}
namespace GlobalTheory.CplLev
theorem _root_.solution (hL : L.Ok Ch sel mu cst G m2) {j : ℕ} (b : L.β j) (P : rowSG Pr sel mu) (κ : GLint X.E (R.N j) P.1)
    (r : AutY X R j) (hr : r ∈ Loc.Cbe (Jat (Pr := Pr) cst.sharp j P.1) (L.h j b P))
    (hrx : ∀ x, r (Loc.inX X.E (R.N j) (cOf R j) x) = Loc.inX X.E (R.N j) (cOf R j) (κ.1 x)) :
    ∃ c : X.Kˣ, LevAt (L.levG j b) (L.levQ j b) P κ c ∧ (c : X.K) = chiInv Ch sel mu cst j P (L.h j b P) r := by
  by_cases hP : P.1 ∈ Pr.vGs
  · have hmem : GlobalTheory.TopStep.redGL _ P.1 κ ∈ (L.levG j b ⟨P.1, hP⟩).H :=
      (hL.grpG j b ⟨P.1, hP⟩ _).2 ⟨κ.1, ⟨r, hr, hrx⟩, fun x hx => GlobalTheory.TopStep.redV_redGL κ hx⟩
    refine ⟨(L.levG j b ⟨P.1, hP⟩).lam ⟨_, hmem⟩, ⟨fun hP' => ⟨hmem, rfl⟩, fun _ hP' => absurd hP hP'⟩, ?_⟩
    exact hL.chrG j b ⟨P.1, hP⟩ ⟨_, hmem⟩ κ.1 r hr hrx fun x hx => GlobalTheory.TopStep.redV_redGL κ hx
  · have hQ := (@Finset.mem_union _ (Classical.decEq _) _ _ _).1 P.2 |>.resolve_left hP
    have hmem : κ ∈ (L.levQ j b ⟨P.1, hQ⟩).H := by
      rw [hL.grpQ, Subgroup.mem_subgroupOf]
      exact ⟨r, hr, hrx⟩
    refine ⟨(L.levQ j b ⟨P.1, hQ⟩).lam ⟨κ, hmem⟩, ⟨fun hP' => absurd hP' hP, fun _ _ => ⟨hmem, rfl⟩⟩, ?_⟩
    exact hL.chrQ j b ⟨P.1, hQ⟩ ⟨κ, hmem⟩ r hr hrx
end GlobalTheory.CplLev

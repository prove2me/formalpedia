-- Prove2me | solution 1 for GlobalTheory.MaxLatStruct.bad_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T16:10:30.007817+00:00
-- url     : https://prove2.me/submissions/d9a981b8-d046-483a-88ec-9f48725be572

import Mathlib
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_a8.hex_1c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocDual
import Definitions.hex_ae.hex_d2.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualLattice
import Definitions.hex_de.hex_9f.Def_Formalism_HermitianLattices_HermitianLatticesProofs_UnimodUnramUnique
import Definitions.hex_91.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MaximalHermitianLatticeLocalStructureDiscriminan
import Theorems.hex_b5.hex_13.Thm_GlobalTheory_MaxLatStruct_exists_tors
import Theorems.hex_60.hex_1b.Thm_GlobalTheory_MaxLatStruct_conj_mem
import Theorems.hex_43.hex_88.Thm_Formalism_HermitianLatticesTheory_dualBasic_mem_dual
import Theorems.hex_c8.hex_0a.Thm_Formalism_HermitianLatticesTheory_locBasic_hcompl_not_mem
import Theorems.hex_f9.hex_55.Thm_Formalism_HermitianLatticesTheory_locBasic_le_locS
import Theorems.hex_e3.hex_cd.Thm_Formalism_HermitianLatticesTheory_locBasic_locS_mono
import Theorems.hex_7d.hex_06.Thm_Formalism_HermitianLatticesTheory_locBasic_mem_hcompl
import Theorems.hex_ea.hex_a3.Thm_Formalism_HermitianLatticesTheory_locBasic_mem_locS
import Theorems.hex_20.hex_75.Thm_Formalism_HermitianLatticesTheory_locDual_dualAt_le
import Theorems.hex_2a.hex_62.Thm_Formalism_HermitianLatticesTheory_locDual_dualAt_loc
import Theorems.hex_a3.hex_a6.Thm_Formalism_HermitianLatticesTheory_locDual_loc_dual_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.Mass Formalism.HermitianLatticesTheory
open scoped ENNReal Classical
noncomputable section
open GlobalTheory GlobalTheory.MaxLatStruct
variable {R K V : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [StarRing K] [Algebra R K]
  [IsFractionRing R K] [AddCommGroup V] [Module K V] [Module R V] [IsScalarTower R K V]
variable {h : V →ₗ⋆[K] V →ₗ[K] K} {M : Submodule R V} {σ : R →+* R}
namespace GlobalTheory.MaxLatStruct
theorem _root_.solution (hσ : ∀ r, algebraMap R K (σ r) = star (algebraMap R K r)) (hs : h.IsSymm)
    (hM : IsMaxLat h M) (hJ : M.colon (dual h M : Set V) ≠ ⊥) (P : Ideal R) :
    P ∈ badP h M ↔ P.IsMaximal ∧ M.colon (dual h M : Set V) ≤ P := by
  have hinj := IsFractionRing.injective R K
  have hstar : ∀ r : R, star (algebraMap R K r) ∈ Set.range (algebraMap R K) := fun r => ⟨σ r, hσ r⟩
  have hσσ : ∀ r, σ (σ r) = r := fun r => hinj (by rw [hσ, hσ, star_star])
  have hU : IsUnimodularAt h P M ↔ loc (K := K) P (dual h M) = loc (K := K) P M := by
    unfold IsUnimodularAt
    rw [locDual_dualAt_loc h hinj hstar,
      ← le_antisymm (locDual_loc_dual_le h P M) (locDual_dualAt_le h hstar P M hM.1.1.fg)]
  have hMd : M ≤ dual h M := fun x hx => (dualBasic_mem_dual h M x).2 fun y hy => hM.1.2 y hy x hx
  refine and_congr_right fun hP => ?_
  have := hP.isPrime
  rw [hU]
  constructor
  · intro hne
    by_contra hJP
    apply hne
    have hc : conjIdeal (K := K) P = P.comap σ := Ideal.ext fun r => conj_mem hσ P r
    have hcm : (P.comap σ).IsMaximal :=
      Ideal.comap_isMaximal_of_surjective σ (fun r => ⟨σ r, hσσ r⟩)
    have hJP' : ¬ M.colon (dual h M : Set V) ≤ P.comap σ := by
      intro hle
      apply hJP
      have hin := (exists_tors hσ hs hM hJ hcm hle).2.1
      intro r hr
      have h1 := (hin r).2 (hle hr)
      rwa [Ideal.mem_comap, hσσ] at h1
    have := hcm.isPrime
    have hex : ∃ s ∈ M.colon (dual h M : Set V), s ∉ P ∧ s ∉ P.comap σ := by
      by_contra hcon
      push Not at hcon
      have : (M.colon (dual h M : Set V) : Set R) ⊆ P ∪ P.comap σ := fun s hs => by
        by_cases h1 : s ∈ P
        · exact Or.inl h1
        · exact Or.inr (hcon s hs h1)
      rcases Ideal.subset_union.1 this with h1 | h1
      exacts [hJP h1, hJP' h1]
    obtain ⟨s, hs1, hs2, hs3⟩ := hex
    refine le_antisymm (fun x hx => ?_) (locBasic_locS_mono _ hMd)
    obtain ⟨t, ht, htx⟩ := locBasic_mem_locS.1 hx
    refine locBasic_mem_locS.2 ⟨s * t, mul_mem (locBasic_mem_hcompl P s hs2 (hc ▸ hs3)) ht, ?_⟩
    rw [mul_smul]
    exact Submodule.mem_colon.1 hs1 _ htx
  · intro hle e
    obtain ⟨y, hy1, hy2, hy3⟩ := (exists_tors hσ hs hM hJ hP hle).1
    have h1 : y ∈ loc (K := K) P M := e ▸ locBasic_le_locS _ _ hy1
    obtain ⟨s, hs1, hs2⟩ := locBasic_mem_locS.1 h1
    obtain ⟨c, p, hp, hcp⟩ := hP.exists_inv (locBasic_hcompl_not_mem (K := K) P s hs1)
    apply hy3
    rw [← one_smul R y, ← hcp, add_smul, mul_smul]
    exact M.add_mem (M.smul_mem c hs2) (hy2 p hp)
end GlobalTheory.MaxLatStruct

-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.BwLat.mem_localization_latticeOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T07:14:00.930589+00:00
-- url     : https://prove2.me/submissions/0f19ac72-b818-4f9e-bc69-1ab29faed01f

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_3e.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseFieldsDefiniteLaws
import Definitions.hex_76.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemClosureIff
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_69.hex_44.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocGen
import Definitions.hex_64.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsBasisAtOfIsLocBasis
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_63.hex_57.Thm_GlobalTheory_CharVal_MaxV_mem_locP
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.BwLat
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms GlobalTheory.LvT.Built.ValLat
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
variable {K ι : Type} [Field K] [NumberField K] [Fintype ι]
variable {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
namespace GlobalTheory.Mem.Col2.BwLat
theorem _root_.solution [StarRing K] (S : GStep E K n) [Finite S.Cl] (emb : ι → E →+* K) (lam : ι → DomWeight n)
    (h : (S.fam emb lam).Ok) (M : S.Cl → Submodule (𝓞 K) (Formalism.L2.DIV.VV K lam)) (w : HeightOneSpectrum (𝓞 K))
    (x : S.FormsK emb lam h) :
    (∃ s : 𝓞 K, s ∉ w.asIdeal ∧ s • x ∈ S.latOf emb lam h M) ↔ ∀ c, x.1 c ∈ localization₂ w.asIdeal (M c) := by
  classical
  constructor
  · rintro ⟨s, hs, hx⟩ c
    exact (mem_locP w _ _).2 ⟨s, hs, hx c⟩
  · intro hx
    haveI := Fintype.ofFinite S.Cl
    choose t ht hx using fun c => (mem_locP w _ _).1 (hx c)
    refine ⟨∏ c, t c, fun hm => ?_, fun c => ?_⟩
    · obtain ⟨a, -, ha⟩ := (Ideal.IsPrime.prod_mem_iff (hp := w.isPrime)).1 hm
      exact ht a ha
    · have h3 := Submodule.smul_mem _ (∏ b ∈ Finset.univ.erase c, t b) (hx c)
      rw [smul_smul, Finset.prod_erase_mul _ _ (Finset.mem_univ c)] at h3
      exact h3
end GlobalTheory.Mem.Col2.BwLat

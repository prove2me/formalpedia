-- Prove2me | solution 1 for GlobalTheory.NL.CrystallineDescent.descend
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T07:43:30.050751+00:00
-- url     : https://prove2.me/submissions/c832ec21-270e-450d-a516-46f9e0575c1e

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_a5.hex_53.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RestrictJumps
import Definitions.hex_42.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusSubOneWittTensorLatticeSurjectiveFixed
import Definitions.hex_2d.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_H1fClassFromWachPairStatement
import Definitions.hex_4d.hex_50.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HodgeTateJumpRestrictFiniteExtStatement
import Definitions.hex_9e.hex_19.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvQPowNygaardExtComesFromBaseFieldStatement
import Definitions.hex_a3.hex_71.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_XNygaardExtComesFromBaseFieldStatement
import Definitions.hex_96.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCocycleMemImageOfCrystallineStatement
import Definitions.hex_93.hex_18.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HerrCocycleOfWittTensorRelationsStatement
import Definitions.hex_3e.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HerrClassOfCocycleValuesStatement
import Definitions.hex_d1.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_H1fClassWachPairJumps
import Theorems.hex_17.hex_de.Thm_GlobalTheory_NL_CrystallineBase_cl_fit
import Theorems.hex_6d.hex_b9.Thm_GlobalTheory_NL_CrystallineBase_fMap_cont
import Theorems.hex_b2.hex_be.Thm_GlobalTheory_NL_CrystallineBase_lam_exists
import Theorems.hex_43.hex_3a.Thm_GlobalTheory_NL_CrystallineBase_push_cocycle
import Theorems.hex_dc.hex_10.Thm_GlobalTheory_NL_CrystallineBase_toTW_zero
import Theorems.hex_e2.hex_2e.Thm_GlobalTheory_T_X_nygaard_ext_comes_from_base_field
import Theorems.hex_86.hex_e1.Thm_GlobalTheory_T_cyclotomicCocycle_mem_image_of_crystalline
import Theorems.hex_78.hex_e3.Thm_GlobalTheory_T_herr_class_of_cocycle_values
import Theorems.hex_0d.hex_6f.Thm_GlobalTheory_T_herr_cocycle_of_witt_tensor_relations
import Theorems.hex_00.hex_35.Thm_GlobalTheory_T_inv_Q_pow_nygaard_ext_comes_from_base_field
import Theorems.hex_6a.hex_22.Thm_GlobalTheory_WittTensorFixed_main
import Theorems.hex_b4.hex_06.Thm_P2M_GlobalTheory_NL_CrystallineBase_res__one_iff_988df5ed9b12
import Theorems.hex_dd.hex_d1.Thm_P2M_GlobalTheory_NL_CrystallineBase_toTW___9eefa58ecc7e

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices GlobalTheory.NL.CrystallineBase
namespace GlobalTheory.NL.CrystallineDescent
set_option maxHeartbeats 40000000 in
private theorem descend_element_of_le_of_eq_K0 (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (l : ℕ) [Fact l.Prime]
    (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL) (K' : FinExt l) (h' : Good K' s LL)
    (hle : K.1 ≤ K'.1) (hK0 : K0 K' = K0 K) (T : Lt K LL) (hT : IsCrys ((D.loc l).PD K) T.ρ) (m : ℕ)
    (y' : ((HW l).W K' s LL h').DD (resLt (K := K) (K' := K') (LL := LL) hle T))
    (hy' : y' ∈ invN ((HW l).W K' s LL h') (resLt (K := K) (K' := K') (LL := LL) hle T) (((HW l).W K' s LL h').Q ^ m)) :
    ∃ y ∈ invN ((HW l).W K s LL h) T (((HW l).W K s LL h).Q ^ m),
      ((F l).E K s LL h).tie.jD T y = toTW hle T (((F l).E K' s LL h').tie.jD (resLt (K := K) (K' := K') (LL := LL) hle T) y') := by
  obtain ⟨y, hy, hjy⟩ := GlobalTheory.T.inv_Q_pow_nygaard_ext_comes_from_base_field D HW F l K s LL h K' h' hle hK0 T hT m y' hy'
  exact ⟨y, hy, hjy⟩
set_option maxHeartbeats 60000000 in
private theorem descend_of_eq_K0_of_isCrys (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (l : ℕ) [Fact l.Prime]
    (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL) (K' : FinExt l) (h' : Good K' s LL)
    (hle : K.1 ≤ K'.1) (hK0 : K0 K' = K0 K) (htop : ((HW l).W K' s LL h').GKs = ⊤)
    (hm : ∀ g : ↥(GK K'), (⟨(g : GQ l), GK_le hle g.2⟩ : ↥(GK K)) ∈ ((HW l).W K s LL h).GKs)
    (hm' : ∀ g : ↥((HW l).W K s LL h).GKs, ((g : ↥(GK K)) : GQ l) ∈ GK K')
    (T : Lt K LL) (hT : IsCrys ((D.loc l).PD K) T.ρ)
    (m : ℕ) (y' z' : ((HW l).W K' s LL h').DD (resLt (K := K) (K' := K') (LL := LL) hle T)) (hyz' : (y', z') ∈ ((HW l).W K' s LL h').divisibleCocycles (resLt (K := K) (K' := K') (LL := LL) hle T))
    (hy' : y' ∈ invN ((HW l).W K' s LL h') (resLt (K := K) (K' := K') (LL := LL) hle T) (((HW l).W K' s LL h').Q ^ m)) (hz' : z' ∈ aN ((HW l).W K' s LL h') (resLt (K := K) (K' := K') (LL := LL) hle T) ((HW l).W K' s LL h').X)
    (P : Prop) (k : (∃ (y z : ((HW l).W K s LL h).DD T) (hyz : (y, z) ∈ ((HW l).W K s LL h).divisibleCocycles T), y ∈ invN ((HW l).W K s LL h) T (((HW l).W K s LL h).Q ^ m) ∧ z ∈ aN ((HW l).W K s LL h) T ((HW l).W K s LL h).X ∧
      ∃ (c : ↥(latticeCocycles (resLat T ((HW l).W K s LL h).GKs))) (c' : ↥(latticeCocycles (resLat (resLt (K := K) (K' := K') (LL := LL) hle T) ((HW l).W K' s LL h').GKs))),
        Submodule.Quotient.mk c = ((HW l).W K s LL h).cl T ⟨(y, z), hyz⟩ ∧
        Submodule.Quotient.mk c' = ((HW l).W K' s LL h').cl (resLt (K := K) (K' := K') (LL := LL) hle T) ⟨(y', z'), hyz'⟩ ∧
        ∀ g, (c : ↥((HW l).W K s LL h).GKs → T.V) g = (c' : ↥((HW l).W K' s LL h').GKs → (resLt (K := K) (K' := K') (LL := LL) hle T).V) (fMap ((HW l).W K s LL h).GKs ((HW l).W K' s LL h').GKs hm' htop g)) → P) : P := by
  obtain ⟨y, hy, hjy⟩ := descend_element_of_le_of_eq_K0 D HW F l K s LL h K' h' hle hK0 T hT m y' hy'
  obtain ⟨z, hz, hjz⟩ := GlobalTheory.T.X_nygaard_ext_comes_from_base_field D HW F l K s LL h K' h' hle hK0 T hT z' hz'
  obtain ⟨b', hb'⟩ := (GlobalTheory.WittTensorFixed.main l K' LL (resLt (K := K) (K' := K') (LL := LL) hle T)).1
    (((F l).E K' s LL h').tie.jD (resLt (K := K) (K' := K') (LL := LL) hle T) y')
  obtain ⟨c', hc'cl, hc'0, hc'g⟩ := cl_fit D HW F K' s LL h' (resLt (K := K) (K' := K') (LL := LL) hle T) y' z' hyz' b' hb'
  obtain ⟨c, hcc', hZf⟩ := push_cocycle (D.locA l) hle T ((HW l).W K s LL h).GKs ((HW l).W K' s LL h').GKs hm' htop c'
  have hb : TWmap (φRW LL) T (toTW hle T b') - toTW hle T b' = ((F l).E K s LL h).tie.jD T y := by
    rw [toTW_φ, hb', hjy]
  have hone : ∀ g : ↥((HW l).W K s LL h).GKs,
      ((HW l).W K' s LL h').resΓ ((fMap ((HW l).W K s LL h).GKs ((HW l).W K' s LL h').GKs hm' htop g : ↥((HW l).W K' s LL h').GKs) : ↥(GK K')) = 1 ↔
        ((HW l).W K s LL h).resΓ (g : ↥(GK K)) = 1 := fun g =>
    (resΓ_one_iff (D.loc l) K' LL _ ((HW l).W K' s LL h') _).trans
      (resΓ_one_iff (D.loc l) K LL _ ((HW l).W K s LL h) _).symm
  have hzero : ∀ g : ↥((HW l).W K s LL h).GKs, ((HW l).W K s LL h).resΓ (g : ↥(GK K)) = 1 →
      Zf (D.locA l) T ((HW l).W K s LL h).GKs c (toTW hle T b') g = 0 := by
    intro g hg
    rw [hZf b' g, hc'0 _ ((hone g).2 hg), toTW_zero]
  obtain ⟨lam', hlam'c, hlam'1, hlam'g, ⟨g', hg'⟩, -⟩ := lam_exists D HW K' s LL h'
  let lam : ↥((HW l).W K s LL h).GKs →* Multiplicative ℤ_[l] := lam'.comp (fHom ((HW l).W K s LL h).GKs ((HW l).W K' s LL h').GKs hm' htop)
  have hlamc : Continuous lam := hlam'c.comp (fMap_cont ((HW l).W K s LL h).GKs ((HW l).W K' s LL h').GKs hm' htop)
  have hlam1 : ∀ g, lam g = 1 → ((HW l).W K s LL h).resΓ (g : ↥(GK K)) = 1 := fun g hg =>
    (hone g).1 ((hlam'1 _).1 hg)
  have hfe : fMap ((HW l).W K s LL h).GKs ((HW l).W K' s LL h').GKs hm' htop (eMap hle ((HW l).W K s LL h).GKs ((HW l).W K' s LL h').GKs hm g') = g' := Subtype.ext (Subtype.ext rfl)
  have hg₁ : lam (eMap hle ((HW l).W K s LL h).GKs ((HW l).W K' s LL h').GKs hm g') = Multiplicative.ofAdd 1 := by
    show lam' (fMap ((HW l).W K s LL h).GKs ((HW l).W K' s LL h').GKs hm' htop (eMap hle ((HW l).W K s LL h).GKs ((HW l).W K' s LL h').GKs hm g')) = _
    rw [hfe, hg']
  have hZ₁ : Zf (D.locA l) T ((HW l).W K s LL h).GKs c (toTW hle T b') (eMap hle ((HW l).W K s LL h).GKs ((HW l).W K' s LL h').GKs hm g') =
      ((F l).E K s LL h).tie.jD T z := by
    rw [hZf b' _, hfe, hc'g g' ((hlam'g g').1 hg'), hjz]
  have hall := GlobalTheory.T.cyclotomicCocycle_mem_image_of_crystalline D HW F l K s LL h T hT c (toTW hle T b') lam hlamc hlam1 hzero _ hg₁ z hz hZ₁
  obtain ⟨lamK, -, -, hlamKg, ⟨g₀, hg₀⟩, -⟩ := lam_exists D HW K s LL h
  have hγ := (hlamKg g₀).1 hg₀
  obtain ⟨z₀, hz₀, hZ₀⟩ := hall g₀
  have hyz := GlobalTheory.T.herr_cocycle_of_witt_tensor_relations D HW F l K s LL h T c (toTW hle T b') y z₀ g₀ hγ hb hZ₀
  exact k ⟨y, z₀, hyz, hy, hz₀, c, c',
    GlobalTheory.T.herr_class_of_cocycle_values D HW F l K s LL h T c (toTW hle T b') y z₀ hyz g₀ hγ hb hzero hZ₀, hc'cl, hcc'⟩
end GlobalTheory.NL.CrystallineDescent
end

set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices GlobalTheory.NL.CrystallineBase
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.CrystallineDescent
set_option maxHeartbeats 4000000
namespace GlobalTheory.NL.CrystallineDescent
theorem _root_.solution (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (l : ℕ) [Fact l.Prime]
    (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL) (K' : FinExt l) (h' : Good K' s LL)
    (hle : K.1 ≤ K'.1) (hK0 : K0 K' = K0 K) (htop : ((HW l).W K' s LL h').GKs = ⊤)
    (hm : ∀ g : ↥(GK K'), (⟨(g : GQ l), GK_le hle g.2⟩ : ↥(GK K)) ∈ ((HW l).W K s LL h).GKs)
    (hm' : ∀ g : ↥((HW l).W K s LL h).GKs, ((g : ↥(GK K)) : GQ l) ∈ GK K')
    (T : Lt K LL) (hT : IsCrys ((D.loc l).PD K) T.ρ)
    (m : ℕ) (y' z' : ((HW l).W K' s LL h').DD (resLt (K := K) (K' := K') (LL := LL) hle T)) (hyz' : (y', z') ∈ ((HW l).W K' s LL h').divisibleCocycles (resLt (K := K) (K' := K') (LL := LL) hle T))
    (hy' : y' ∈ invN ((HW l).W K' s LL h') (resLt (K := K) (K' := K') (LL := LL) hle T) (((HW l).W K' s LL h').Q ^ m)) (hz' : z' ∈ aN ((HW l).W K' s LL h') (resLt (K := K) (K' := K') (LL := LL) hle T) ((HW l).W K' s LL h').X) :
    ∃ (y z : ((HW l).W K s LL h).DD T) (hyz : (y, z) ∈ ((HW l).W K s LL h).divisibleCocycles T), y ∈ invN ((HW l).W K s LL h) T (((HW l).W K s LL h).Q ^ m) ∧ z ∈ aN ((HW l).W K s LL h) T ((HW l).W K s LL h).X ∧
      ∃ (c : ↥(latticeCocycles (resLat T ((HW l).W K s LL h).GKs))) (c' : ↥(latticeCocycles (resLat (resLt (K := K) (K' := K') (LL := LL) hle T) ((HW l).W K' s LL h').GKs))),
        Submodule.Quotient.mk c = ((HW l).W K s LL h).cl T ⟨(y, z), hyz⟩ ∧
        Submodule.Quotient.mk c' = ((HW l).W K' s LL h').cl (resLt (K := K) (K' := K') (LL := LL) hle T) ⟨(y', z'), hyz'⟩ ∧
        ∀ g, (c : ↥((HW l).W K s LL h).GKs → T.V) g = (c' : ↥((HW l).W K' s LL h').GKs → (resLt (K := K) (K' := K') (LL := LL) hle T).V) (fMap ((HW l).W K s LL h).GKs ((HW l).W K' s LL h').GKs hm' htop g) := descend_of_eq_K0_of_isCrys D HW F l K s LL h K' h' hle hK0 htop hm hm' T hT m y' z' hyz' hy' hz' _ id
end GlobalTheory.NL.CrystallineDescent

/- File-local marks: they keep these theorems out of the premise index written with the .olean, are not exported and change no statement or proof. -/
set_option allowUnsafeReducibility true in
attribute [local instance_reducible] GlobalTheory.NL.CrystallineDescent.descend_element_of_le_of_eq_K0
  GlobalTheory.NL.CrystallineDescent.descend_of_eq_K0_of_isCrys _root_.solution

-- Prove2me | solution 1 for GlobalTheory.HeckeLiftsCompare.exists_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-08T02:01:34.698575+00:00
-- url     : https://prove2.me/submissions/d109528d-fafc-4cc5-8c13-8c319159d68f

import Mathlib
import Definitions.hex_33.hex_05.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_LocalTransferIntertwiners
import Definitions.hex_c7.hex_49.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_LocalizationParts
import Definitions.hex_a3.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DcOpCommOfCommute
import Definitions.hex_4b.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_LocSplitProdRight
import Definitions.hex_7f.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ForallExistsTransfer
import Definitions.hex_91.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TypePlacesNotPairwiseConjugate
import Definitions.hex_de.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankWeightComponentEq
import Definitions.hex_a6.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClassPresExtMemExtBijIsom
import Definitions.hex_16.hex_12.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeOpsIffHeckeLiftsAt
import Theorems.hex_1c.hex_19.Thm_GlobalTheory_HeckeLiftsCompare_transport_local
import Theorems.hex_a6.hex_ef.Thm_Formalism_DivisionValues_ValuationRepresentative_conjPl_conjPl
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_35.hex_3d.Thm_GlobalTheory_DoubleCosetAdjoint_Rel_symm
import Theorems.hex_7c.hex_f6.Thm_GlobalTheory_HeckeLabels_exists_isCosetRep
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_68.hex_48.Thm_GlobalTheory_SplitHeckeAdj_chi_eq
import Theorems.hex_5b.hex_f0.Thm_GlobalTheory_SplitHeckeAdj_commute_compl
import Theorems.hex_1f.hex_4f.Thm_GlobalTheory_SplitHeckeAdj_eq_conj_of_isConjPl
import Theorems.hex_5f.hex_e2.Thm_GlobalTheory_SplitHeckeAdj_fin_lift
import Theorems.hex_50.hex_26.Thm_GlobalTheory_SplitHeckeAdj_mem_J
import Theorems.hex_05.hex_b2.Thm_GlobalTheory_SplitHeckeAdj_transport_local
import Theorems.hex_29.hex_22.Thm_GlobalTheory_T_level_hyperspecial_trivialCharacter_splits_off_places
import Theorems.hex_5f.hex_71.Thm_GlobalTheory_T_supported_subgroup_split_commute_primeIdempotents
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult
open GlobalTheory GlobalTheory.HeckeLiftsCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
set_option maxHeartbeats 800000
namespace GlobalTheory.HeckeLiftsCompare
theorem _root_.solution (V : HSp D) (β : GL (Fin V.rank) (EAf D)) (Λ : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E))
    (L : LevDat D.host.E ℂ V.rank) (hβ : IsBaseFrame V β Λ 1) {P : Pl D.host.E} (hP : IsConjPl P P)
    (hoff : ∀ PP, PP ∈ L.Pg ∨ PP ∈ L.Q → ¬ IsConjPl PP PP) :
    ∃ Lc : Subgroup (Bridge.Gf V), (∀ x, x ∈ Lc ↔ IndefiniteRowSideFullHecke.LocalHeckeLifts.IsLocAt V P x) ∧ HkB.LocSplit (levEnv V β L).J Lc ∧
      (∀ k : (levEnv V β L).J, (k : Bridge.Gf V) ∈ Lc → (levEnv V β L).χ k = 1) ∧
      ∀ x ∈ Lc, ∃ B : Finset (Bridge.Gf V), (∀ a ∈ B, a ∈ Lc) ∧ Bridge.IsDC (levEnv V β L).J x B := by
  classical
  obtain ⟨e, he, h1, -⟩ := exists_idem hP
  obtain ⟨hff, hcf, hG, -⟩ := (GlobalTheory.T.supported_subgroup_split_commute_primeIdempotents V).2.2.1 P e e he
  have hone : ((1 : ℕ) : 𝓞 D.host.E) ∉ P.asIdeal := by
    rw [Nat.cast_one]; exact (Ideal.ne_top_iff_one _).1 P.isPrime.ne_top
  have hoff' : ∀ PP, PP ∈ (flag1L L).Pg ∨ PP ∈ (flag1L L).Q → PP ≠ P ∧ ¬ IsConjPl PP P := fun PP h => by
    refine ⟨fun e => hoff PP h (e ▸ hP), fun hc => hoff PP h ?_⟩
    have e1 := SplitHeckeAdj.eq_conj_of_isConjPl hc
    have e2 := SplitHeckeAdj.eq_conj_of_isConjPl hP
    have e3 : PP = P := by rw [e2, e1, Formalism.DivisionValues.ValuationRepresentative.conjPl_conjPl]
    exact e3 ▸ hP
  obtain ⟨-, hχ, hsp⟩ := (GlobalTheory.T.level_hyperspecial_trivialCharacter_splits_off_places V β Λ 1 (flag1L L) hβ).2 P e e he hone hoff'
  have h5 := transport_local (SplitHeckeAdj.fin V) (GfC V) (levG V β (flag1L L)) (IdemSupport.suppGroup V e) (levEnv V β L).J
    (SuppF V (1 - e)) (fun k => ((levEnv V β L).χ k : ℂ)) (levChi V β (flag1L L)) (SplitHeckeAdj.fin_lift V)
    (fun g => SplitHeckeAdj.mem_J V β L) (fun g hg => hg.1) hG (fun g g' => SplitHeckeAdj.commute_compl V e hff hcf)
    (fun g => SplitHeckeAdj.chi_eq V β L) hχ hsp fun α hα => by
      have h6 := HeckeLabels.exists_isCosetRep V β (flag1L L) he hα
      exact h6.imp fun Rr h => ⟨h.1, fun γ hγ => (h.2.1 γ hγ).2, h.2.2⟩
  refine ⟨(IdemSupport.suppGroup V e).map (SplitHeckeAdj.fin V), fun x => ⟨fun hx => ?_, fun hx => ?_⟩, h5.1,
    fun k hk => Units.ext (h5.2.1 k hk), h5.2.2⟩
  · exact hx.elim fun g hg => ⟨e, g, (h1 e).2 rfl, hG g hg.1, hg.1, (congrArg Subtype.val hg.2).symm⟩
  · exact hx.elim fun f hf => hf.elim fun g hg => ⟨g, (h1 f).1 hg.1 ▸ hg.2.2.1, Subtype.ext hg.2.2.2.symm⟩
end GlobalTheory.HeckeLiftsCompare

-- Prove2me | solution 1 for GlobalTheory.Ker.HatLat.hatA_tens
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T09:47:18.526099+00:00
-- url     : https://prove2.me/submissions/d3e041ce-41ec-4c13-9aca-bbb80c157e40

import Mathlib
import Definitions.hex_5b.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsWeakOfDatum
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_fa.hex_54.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_SmulBasisMemHatIff
import Definitions.hex_75.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_AddNsmulResidueAssoc
import Definitions.hex_c1.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsOpenNsmulCompletedHomLatticeFiniteAdelic
import Definitions.hex_b0.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsCompactLatticeStabilizerBoundedReal
import Definitions.hex_b8.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_CompletedTensorLatticeStrongApproxOpenCompact
import Theorems.hex_4a.hex_af.Thm_GlobalTheory_Ker_HatLat_smul_mem_tens
import Theorems.hex_6f.hex_bc.Thm_GlobalTheory_Ker_HatLat_tens_fg
import Theorems.hex_da.hex_87.Thm_GlobalTheory_Ker_HatLat_tens_den
import Theorems.hex_58.hex_95.Thm_GlobalTheory_Ker_HatLat_fT_mem
import Theorems.hex_b7.hex_6e.Thm_GlobalTheory_Ker_HatLat_inf_eq_zero_of_mem
import Theorems.hex_8c.hex_c6.Thm_GlobalTheory_Ker_HatLat_isCompact_hatG
import Theorems.hex_9d.hex_df.Thm_GlobalTheory_Ker_HatLat_exists_nsmul_mem_open
import Theorems.hex_f2.hex_98.Thm_GlobalTheory_Ker_HatLat_exists_mod
import Theorems.hex_9d.hex_12.Thm_GlobalTheory_Ker_HatLat_exists_rat
import Theorems.hex_93.hex_c7.Thm_GlobalTheory_Ker_HatLat_isOpen_nsmul
import Theorems.hex_67.hex_bb.Thm_GlobalTheory_Ker_HatLat_mem_of_fT_mem
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate Real Classical Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Ker GlobalTheory.Ker.HatLat
namespace GlobalTheory.Ker.HatLat
theorem _root_.solution : ∀ (D : D7) (S T : HSp D) (C : Ctx S T), ∀ (Λ : Lt D.host.E S.rank) (L : Lt D.host.E T.rank), (Λ.FG ∧ Submodule.span D.host.E (Λ : Set (Fin S.rank → D.host.E)) = ⊤) → (L.FG ∧ Submodule.span D.host.E (L : Set (Fin T.rank → D.host.E)) = ⊤) → (∀ u, IsFinPt u → ∃ y : Matrix (Fin S.rank) (Fin T.rank) D.host.E, u - finW S T y ∈ hatA S T (tens Λ L)) ∧ (∀ y : Matrix (Fin S.rank) (Fin T.rank) D.host.E, finW S T y ∈ hatA S T (tens Λ L) ↔ y ∈ tens Λ L) ∧ (∀ u ∈ hatA S T (tens Λ L), IsFinPt u ∧ ∀ N : ℕ, 0 < N → ∃ y ∈ tens Λ L, ∃ u' ∈ hatA S T (tens Λ L), u = finW S T y + N • u') ∧ (∀ U : AddSubgroup (WO S T), IsOpen (U : Set (WO S T)) → ∃ N : ℕ, 0 < N ∧ ∀ u ∈ hatA S T (tens Λ L), N • u ∈ U) ∧ (∀ N : ℕ, 0 < N → IsOpen {w : WO S T | ∃ u ∈ hatA S T (tens Λ L), IsRealPt (w - N • u)}) ∧ IsCompact (hatA S T (tens Λ L) : Set (WO S T)) := by
  intro D S T _ Λ L hΛ hL
  have hO : ∀ c : 𝓞 D.host.F, ∀ y ∈ tens Λ L, (c : D.host.F) • y ∈ tens Λ L := fun c y hy =>
    smul_mem_tens Λ L (algebraMap (𝓞 D.host.F) (𝓞 D.host.E) c) hy
  have hfg := tens_fg Λ L hΛ.1 hL.1
  have hden := tens_den Λ L hΛ.2 hL.2
  have h1 : (1 : Af D.host.F) ∈ intG D.host.F := fun v => one_mem (v.adicCompletionIntegers D.host.F)
  exact ⟨fun u hu => exists_rat (F := D.host.F) hden hu,
    fun y => ⟨fun hy => mem_of_fT_mem hO hfg hden hy, fun hy => fT_mem h1 hy⟩,
    fun u hu => ⟨inf_eq_zero_of_mem (F := D.host.F) hu, fun N hN => exists_mod hO hN hu⟩,
    fun U hU => exists_nsmul_mem_open (F := D.host.F) hfg U hU,
    fun N hN => isOpen_nsmul (F := D.host.F) hden hN, isCompact_hatG (F := D.host.F) hfg⟩
end GlobalTheory.Ker.HatLat

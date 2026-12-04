-- Prove2me | solution 1 for GlobalTheory.LevelEquivCompare.reading_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:28:56.130189+00:00
-- url     : https://prove2.me/submissions/c13561af-87e9-468e-84de-89eb41158bd8

import Mathlib
import Definitions.hex_5b.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapT
import Definitions.hex_f1.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_FWTie
import Definitions.hex_34.hex_6c.Def_Formalism_LocalToGlobal_ProjectiveLattices_FnDefC
import Definitions.hex_1b.hex_f2.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ColumnDataLaws
import Definitions.hex_37.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ActLevAndActBC
import Definitions.hex_d6.hex_41.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsEmbExt
import Definitions.hex_37.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WeightExponentsEmbeddingsDegree
import Definitions.hex_3a.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EquivAtRecordOfEquivRow
import Theorems.hex_08.hex_1a.Thm_GlobalTheory_LevelEquivCompare_isBC_rulBC
import Theorems.hex_6a.hex_db.Thm_Formalism_L2_Pj_rdU_unfBC
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_37.hex_4f.Thm_GlobalTheory_FieldBC_actLev_and_actBC
import Theorems.hex_94.hex_2a.Thm_GlobalTheory_FieldBC_rulBC_cusp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_eb.hex_d9.Thm_GlobalTheory_SecFieldChange_cuspBC_holds
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LevelEquivCompare
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open Formalism Formalism.IndefR Formalism.IndefR.FWT Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links
  Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.FieldBC GlobalTheory.IndefiniteRowSideFullHecke.ColumnDataLaws
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c c' : Coeff l} (hle : c.F ≤ c'.F) {r : ℕ} {G : Type} [Group G]
  {lev : G → (Dw.La →ₗ[𝓞 D.host.E] Dw.La) × (Dw.La →ₗ[𝓞 D.host.E] Dw.La)}
namespace GlobalTheory.LevelEquivCompare
theorem _root_.solution (hL : ActLev (Xo := Xo) c lev) (U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r) (σ' : c'.F →+* ℂ) (g : G)
    (a : (D.host.E →+* ℂ) × ℕ → ℕ) (n : ℕ) (Φ Ψ : FDSec (U (σ'.comp (incF c c' hle))).X →ₗ[ℂ] ℂ) :
    (∀ f ∈ cusp Xo c U a n, Φ (rdU (U _) (actLev c lev g f)) = Ψ (rdU (U _) f)) ↔
      ∀ f' ∈ cusp Xo c' (unfBC hle U) a n,
        Φ (rdU (unfBC hle U σ') (actLev c' lev g f')) = Ψ (rdU (unfBC hle U σ') f') := by
  obtain ⟨hL', hB⟩ := actLev_and_actBC D H Dw l Xo c c' hle G lev hL
  constructor
  · intro h f' hf'
    obtain ⟨m, as, fs, hfs, hBC⟩ := GlobalTheory.SecFieldChange.cuspBC_holds hle U a n f' hf'
    rw [rdU_unfBC hle U σ' hBC, rdU_unfBC hle U σ' (hB a n g m as fs f' hf'.1 (fun i => (hfs i).1) hBC), map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, map_smul, h _ (hfs i)]
  · intro h f hf
    have h1 := ((rulBC_cusp _ H Dw l Xo c c' hle r U a n f hf.1).2).2 hf
    have h2 := h _ h1
    have hBC := isBC_rulBC hle hf.1
    rw [rdU_unfBC hle U σ' hBC, rdU_unfBC hle U σ' (hB a n g 1 _ _ _ h1.1 (fun _ => hf.1) hBC), Fin.sum_univ_one,
      Fin.sum_univ_one, map_one, one_smul, one_smul] at h2
    exact h2
end GlobalTheory.LevelEquivCompare

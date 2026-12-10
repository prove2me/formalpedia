-- Prove2me | solution 1 for GlobalTheory.CovTop.Inhab.exists_root
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T08:48:18.433408+00:00
-- url     : https://prove2.me/submissions/8b61f30f-453b-49b5-9d73-675e4f8e1557

import Mathlib
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_f1.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_FWTie
import Definitions.hex_57.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClassPins
import Definitions.hex_32.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompHt
import Definitions.hex_5b.hex_a3.Def_Formalism_SharpRestriction_Divisibility_PlaceRankTwoOne
import Definitions.hex_7d.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsProbabilityMeasureMuPart
import Definitions.hex_46.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFlatSecRankZero
import Definitions.hex_e9.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHomogeneousCompIdeal
import Definitions.hex_31.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DividedWeightUnique
import Definitions.hex_0a.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCoversOfGuard
import Definitions.hex_2f.hex_df.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_NonemptyFrPtComplex
import Definitions.hex_70.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormNegCmConstantEqAtAllEmbeddings
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Pj Formalism.IndefR.Links Formalism.IndefR.FWT
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt
open scoped TensorProduct
open GlobalTheory GlobalTheory.CovTop
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
open GlobalTheory.CovTop.Inhab
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.JoinChr Formalism.L2.Host
open scoped Pointwise
namespace GlobalTheory.CovTop.Inhab
theorem _root_.solution (h : 5 ≤ D.host.splitBound) : ∃ s : ℤ, (15 : ℤ) ∣ s ^ 2 + D.host.d := by
  have h3 := D.host.split_small 3 (by norm_num) (by norm_num) (by omega)
  have h5 := D.host.split_small 5 (by norm_num) (by norm_num) h
  rw [jacobiSym.mod_left] at h3 h5
  generalize (D.host.d : ℤ) = d at h3 h5 ⊢
  have a3 : -d % 3 = 1 := by
    have : -d % 3 = 0 ∨ -d % 3 = 1 ∨ -d % 3 = 2 := by omega
    push_cast at h3
    rcases this with h | h | h
    · rw [h] at h3; norm_num at h3
    · exact h
    · rw [h] at h3; norm_num at h3
  have a5 : -d % 5 = 1 ∨ -d % 5 = 4 := by
    have : -d % 5 = 0 ∨ -d % 5 = 1 ∨ -d % 5 = 2 ∨ -d % 5 = 3 ∨ -d % 5 = 4 := by omega
    push_cast at h5
    rcases this with h | h | h | h | h
    · rw [h] at h5; norm_num at h5
    · exact Or.inl h
    · rw [h] at h5; norm_num at h5
    · rw [h] at h5; norm_num at h5
    · exact Or.inr h
  rcases a5 with h | h
  · exact ⟨1, by omega⟩
  · exact ⟨2, by omega⟩
end GlobalTheory.CovTop.Inhab

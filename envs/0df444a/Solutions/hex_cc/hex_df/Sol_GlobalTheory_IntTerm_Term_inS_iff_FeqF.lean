-- Prove2me | solution 1 for GlobalTheory.IntTerm.Term.inS_iff_FeqF
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:07:32.962093+00:00
-- url     : https://prove2.me/submissions/a417b693-8868-4c9e-90cb-d57c96023fb4

import Mathlib
import Definitions.hex_5f.hex_04.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PrimInIffSubsingleton
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_3f.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GqPtOfNeZeroIff
import Theorems.hex_b3.hex_09.Thm_GlobalTheory_IntTerm_Move_transp
import Theorems.hex_a9.hex_03.Thm_GlobalTheory_IntTerm_Transp_unip_iff
import Theorems.hex_7d.hex_d6.Thm_GlobalTheory_IntTerm_Unip_exists_UO
import Theorems.hex_d8.hex_22.Thm_GlobalTheory_IntTerm_inN_one
import Theorems.hex_c1.hex_5e.Thm_GlobalTheory_IntTerm_up_one
import Theorems.hex_3a.hex_de.Thm_GlobalTheory_SgGlob_latMap_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.SgAlg GlobalTheory.SgGlob IsDedekindDomain
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.IntTerm
variable {E : Type} [Field E] [NumberField E] {σ : E →+* E} {n r g : ℕ} {J : Matrix (Fin n) (Fin n) E}
  {T T' : E} {P A B : Matrix (Fin n) (Fin (r + 1)) E} {Λ : Submodule (𝓞 E) (Fin n → E)}
open GlobalTheory.IntTerm.Term
variable (t : Term σ J T' g P)
variable {t}
variable (t)
theorem solution (hJ : IsUnit J.det) (hP : IsFrame σ J T P) : t.inS ↔ t.FeqF := by
  refine ⟨fun h => ?_, fun h => (Transp.unip_iff hJ (Move.transp hP h)).2 ⟨1, up_one, by simp⟩⟩
  obtain ⟨a, ha, e⟩ := Unip.exists_UO h ⟨hP, t.lat_mem.2⟩ t.adm.1.2.1
  exact ⟨1, ⟨inN_one, latMap_one _⟩, a, ha, by rwa [Matrix.one_mul]⟩

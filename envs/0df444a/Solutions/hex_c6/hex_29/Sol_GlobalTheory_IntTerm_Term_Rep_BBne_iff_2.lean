-- Prove2me | solution 2 for GlobalTheory.IntTerm.Term.Rep.BBne_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:51:28.033297+00:00
-- url     : https://prove2.me/submissions/7193a99e-329d-42a0-94a1-f567c08a542c

import Mathlib
import Definitions.hex_5f.hex_04.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PrimInIffSubsingleton
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_3f.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GqPtOfNeZeroIff
import Theorems.hex_9b.hex_79.Thm_GlobalTheory_IntTerm_Transp_defLat_eq
import Theorems.hex_2e.hex_e5.Thm_GlobalTheory_IntTerm_Transp_symm
import Theorems.hex_bc.hex_b3.Thm_GlobalTheory_IntTerm_defectAt_latMap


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
namespace GlobalTheory.IntTerm.Term
namespace Rep
theorem _root_.solution (h : t.Rep Λ A) (hJ : IsUnit J.det) (hP : IsFrame σ J T P) (hΛ : Λ ∈ FrameLats σ J P)
    (F : Type) [Field F] [Algebra F E] (p : HeightOneSpectrum (𝓞 F)) :
    t.BBne F p ↔ DefectAt F (defLat g Λ P A) Λ p := by
  obtain ⟨s, hs, e1, e2⟩ := Transp.defLat_eq (g := g) hJ hP.1 t.lat_mem.2 hΛ.2 h
  rw [← e2]
  conv_rhs => enter [3]; rw [← e1]
  exact (defectAt_latMap F hs p).symm
end Rep
end GlobalTheory.IntTerm.Term

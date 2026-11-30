-- Prove2me | solution 1 for GlobalTheory.ThickOrbit.exists_pow_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-25T08:06:24.730786+00:00
-- url     : https://prove2.me/submissions/7a81c0fa-ebcc-4838-be97-7deff63c6f5c

import Mathlib
import Definitions.hex_12.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FractionFieldToGenericStalkAlgebraMapEq
import Definitions.hex_7e.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsHermND
import Definitions.hex_d5.hex_49.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsIntegralIff
import Definitions.hex_00.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ComplementReferenceCompactSubgroup
import Definitions.hex_59.hex_23.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_HermLat
import Definitions.hex_83.hex_4f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NcardImageOfLe
import Definitions.hex_bb.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsPrincipalIdealRingOfHenselian
import Definitions.hex_bc.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CongruentOneMatricesTransitiveNearHermitianStatement
import Definitions.hex_8a.hex_be.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MatrixCongruentOneModUniformizerPowGroupAndOrbitStatement
import Definitions.hex_78.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIsometryNearIdentityCloseTuplesStatement
import Definitions.hex_b1.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIsometryTupleMatrixRightMulNearIdentityStatement
import Definitions.hex_40.hex_30.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AlgMem
import Definitions.hex_5d.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ThickOrbitSelfDualUnramifiedLattice
import Theorems.hex_f2.hex_b4.Thm_GlobalTheory_ThickOrbit_pow_mem
import Theorems.hex_84.hex_d2.Thm_GlobalTheory_ThickOrbit_smul_mem
import Theorems.hex_06.hex_bb.Thm_GlobalTheory_ThickOrbit_pow_add_smul
import Theorems.hex_6b.hex_7e.Thm_GlobalTheory_ThickOrbit_exists_pow_smul_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_88.hex_9d.Thm_GlobalTheory_PowMulMem_exists_pow_smul_mem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks



set_option autoImplicit false
open ValuativeRel Formalism.MainNotions.S.Loc GlobalTheory.HL MeasureTheory
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.ThickOrbit
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [CharZero F] {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E]
namespace GlobalTheory.ThickOrbit
theorem _root_.solution (L : LocE F E) {ϖ : 𝒪[F]} (hϖ : Irreducible ϖ) {n : ℕ}
    {Λ Λ' : Submodule L.O (Fin n → E)} (hΛ : IsLat L Λ) (hΛ' : IsLat L Λ') :
    ∃ k : ℕ, ∀ v ∈ Λ', algebraMap F E ((ϖ : F) ^ k) • v ∈ Λ := by
  obtain ⟨s, hs⟩ := hΛ'.1
  choose k hk using exists_pow_smul_mem L hϖ hΛ
  refine ⟨s.sup k, fun v hv => ?_⟩
  rw [← hs] at hv
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' (Finset.le_sup (f := k) hx)
    rw [hd, pow_add_smul]
    exact smul_mem L (pow_mem L ϖ d) (hk x)
  | zero => simp
  | add x y _ _ hx hy => rw [smul_add]; exact Λ.add_mem hx hy
  | smul c x _ hx =>
    rw [smul_comm]; exact Λ.smul_mem c hx
end GlobalTheory.ThickOrbit

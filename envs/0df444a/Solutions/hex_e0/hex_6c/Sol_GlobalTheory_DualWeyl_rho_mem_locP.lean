-- Prove2me | solution 1 for GlobalTheory.DualWeyl.rho_mem_locP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T03:52:07.261122+00:00
-- url     : https://prove2.me/submissions/60f5acd8-71b3-4640-abfd-778a325d0779

import Mathlib
import Definitions.hex_61.hex_5d.Def_Formalism_SatakeDualWeyl_DualWeylRepApply
import Definitions.hex_28.hex_b2.Def_Formalism_HarderNarasimhan_StatementPl
import Definitions.hex_60.hex_bb.Def_Formalism_LocalRingCardinality_DataArith
import Definitions.hex_68.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeHasBasisAtEveryFinitePlace
import Definitions.hex_53.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ActPMemLocPNabStdOfIsBasisAt
import Definitions.hex_45.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IntegralConjInnerMulInnerOfIsEmptyEquiv
import Definitions.hex_5d.hex_55.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsUnitaryMulTriangular
import Theorems.hex_93.hex_97.Thm_GlobalTheory_DualWeyl_rho_smul
import Theorems.hex_a3.hex_f2.Thm_GlobalTheory_DualWeyl_baseChange_rho
import Theorems.hex_83.hex_cd.Thm_GlobalTheory_DualWeyl_mem_stdLat
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain MeasureTheory
open Formalism.GradedWeylDivisibility (dualWeyl rowAct initMinor lpMinor hw shapeDeg colW initW nuNext ssIdx)
open scoped Matrix ComplexConjugate InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.DualWeyl
variable {N : ℕ}
open Formalism.L2.DIV (colLat IsBasisAt toK gLat)
open Formalism.HermitianLatticesTheory (localization₂)
variable {K : Type} [Field K] [NumberField K] {la : Fin N → ℕ}
namespace GlobalTheory.DualWeyl
theorem _root_.solution (w : HeightOneSpectrum (𝓞 K)) {g : Matrix (Fin N) (Fin N) K} {t : 𝓞 K}
    (ht : t ∈ w.asIdeal.primeCompl) {A : Matrix (Fin N) (Fin N) (𝓞 K)}
    (hA : A.map (algebraMap (𝓞 K) K) = algebraMap (𝓞 K) K t • g) {f : nabla la K}
    (hf : f ∈ localization₂ w.asIdeal (stdLat la K)) : rho la K g f ∈ localization₂ w.asIdeal (stdLat la K) := by
  obtain ⟨s, hs, hf⟩ := hf
  obtain ⟨p, hp⟩ := mem_stdLat.mp hf
  refine ⟨t ^ size la * s, Submonoid.mul_mem _ (Submonoid.pow_mem _ ht _) hs, mem_stdLat.mpr ⟨rho la _ A p, ?_⟩⟩
  rw [baseChange_rho, hA, hp, rho_smul, LinearMap.map_smul_of_tower, mul_smul, ← map_pow,
    IsScalarTower.algebraMap_smul]
  rfl
end GlobalTheory.DualWeyl

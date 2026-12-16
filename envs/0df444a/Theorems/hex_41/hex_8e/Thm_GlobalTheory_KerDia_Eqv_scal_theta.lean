-- Prove2me | Theorems.hex_41.hex_8e.Thm_GlobalTheory_KerDia_Eqv_scal_theta
-- name    : GlobalTheory.KerDia.Eqv.scal_theta
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T13:22:23.712329+00:00
-- url     : https://prove2.me/theorems/418e7572-31b7-5163-af45-29ebf810816b
-- title:
--   Eqv: scal theta
-- statement:
--   The Eqv construction uses the scal theta property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/PolOfFnOfOne.lean#L407-L448
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/PolOfFnOfOne.lean#L407-L448

import Mathlib
import Definitions.hex_99.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_KmapEq
import Definitions.hex_2e.hex_11.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_KmapOfOkOfVecP
import Definitions.hex_7a.hex_75.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ThetaStepDistributionEquivariantRational
import Definitions.hex_94.hex_84.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_XiEntryInvariant
import Definitions.hex_1e.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FirstCoupledKernelEquivariantCosets
import Definitions.hex_a3.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_KAtTopEquiv
import Definitions.hex_b9.hex_83.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThetaLocalEquivalence_ThEquivPOf
import Definitions.hex_79.hex_f5.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThetaLocalEquivalence_ThEquivPStepCIff
import Definitions.hex_22.hex_99.Def_Formalism_LocalToGlobal_KernelLattices_ENatEq
import Definitions.hex_73.hex_80.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OrdSubConjEqNeg
import Definitions.hex_d7.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GmapToAddSubgroup
import Definitions.hex_72.hex_98.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_RkVolLaHyp
import Definitions.hex_e4.hex_b6.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_RkConj
import Definitions.hex_3c.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PolOfFnOfOne
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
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
open GlobalTheory GlobalTheory.KerDia GlobalTheory.KerDia.Eqv
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker
variable {X : Fields} (A : Amb X) {a b : ℕ} {Sa SB : Finset (HeightOneSpectrum (𝓞 X.E))}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {mU : HeightOneSpectrum (𝓞 X.E) → X.Kˣ} {mI sS sT : SB → X.E → X.K}

theorem GlobalTheory.KerDia.Eqv.scal_theta {e : X.Tau → ℤ} (hC : A.ThCEq a b Sa) (hχ : A.ChiLaw a b) (hMa : MuProdLaw a sel SB mU mI e)
    (hMb : MuProdLaw b sel SB mU mI e) (hDa : MuDetLaw a mI sS) (hDb : MuDetLaw b mI sS) (hU : UnitInv sS sT)
    (γ : UF X.E a) (γ' : UF X.E b) {N : Submodule (𝓞 X.E) (Sp X.E a)} {N' : Submodule (𝓞 X.E) (Sp X.E b)} (hN : IsSdLat N)
    (hN' : IsSdLat N') (fr : Frs X.E a SB) (fr' : Frs X.E b SB) (κ : GLQ X.E a SB) (κ' : GLQ X.E b SB) {cA cB : ℕ} (hA : 0 < cA)
    (hB : 0 < cB) {Ξ Ξ' : HomE X.E a b → X.K} (hΞ : GlobalTheory.IndefiniteRowSideFullHecke.IndexExponentDegree.InBox Sa cA cB N N' Ξ) (r : X.K)
    (law : ∀ x, Ξ' (γ'.1.toLinearMap ∘ₗ x ∘ₗ γ.1.symm.toLinearMap) * ∏ P : SB, (sS P ((LinearEquiv.det (κ P).1 : X.Eˣ) : X.E) *
      sT P ((LinearEquiv.det (κ' P).1 : X.Eˣ) : X.E)) = r * Ξ x) (z : VCx X.Tau a b) :
    A.σ₀ (muInvDet sel SB mU mI (gmap γ.1 N) (fun P => γ.1 * (fr P * (κ P).1)) *
        (muInvDet sel SB mU mI (gmap γ'.1 N') fun P => γ'.1 * (fr' P * (κ' P).1))⁻¹) * (A.chiF a b (gmap γ.1 N) (gmap γ'.1 N'))⁻¹ *
        thC (X.embC A.σ₀) A.δ A.d A.sc A.AA Sa (gmap γ.1 N) (gmap γ'.1 N') (cA * cB) (fun x => A.σ₀ (Ξ' x))
          (A.e a b (gmap γ.1 N) (gmap γ'.1 N')) z =
      (∏ τ, X.embC A.σ₀ τ ((LinearEquiv.det γ.1 : X.Eˣ) : X.E) ^ (e τ - ((b / 2 : ℕ) : ℤ)))⁻¹ *
        (∏ τ, X.embC A.σ₀ τ ((LinearEquiv.det γ'.1 : X.Eˣ) : X.E) ^ (e τ - ((a / 2 : ℕ) : ℤ))) * A.σ₀ r *
        (A.σ₀ (muInvDet sel SB mU mI N fr * (muInvDet sel SB mU mI N' fr')⁻¹) * (A.chiF a b N N')⁻¹) *
        thC (X.embC A.σ₀) A.δ A.d A.sc A.AA Sa N N' (cA * cB) (fun x => A.σ₀ (Ξ x)) (A.e a b N N') (A.pullV a b γ.1 γ'.1 z) := by sorry

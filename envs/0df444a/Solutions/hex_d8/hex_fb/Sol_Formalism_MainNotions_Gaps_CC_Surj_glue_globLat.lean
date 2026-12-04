-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.CC.Surj.glue_globLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:44:30.536295+00:00
-- url     : https://prove2.me/submissions/26796c95-7695-4066-915e-0edad569f50e

import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_d9.hex_c8.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsAsmHformSmulRight
import Definitions.hex_ef.hex_cf.Def_Formalism_HermitianLattices_FinalNeighbourConstruct
import Definitions.hex_f8.hex_a3.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountStmt
import Definitions.hex_a8.hex_14.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IntegerDenominator
import Definitions.hex_7e.hex_3b.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountSurj
import Theorems.hex_1e.hex_13.Thm_Formalism_MainNotions_Gaps_CC_Surj_smul_glueM
import Theorems.hex_2d.hex_79.Thm_Formalism_MainNotions_Gaps_CC_Surj_glueGL_mem_UJ
import Theorems.hex_18.hex_18.Thm_Formalism_MainNotions_Gaps_CC_Surj_sigR_inclAd
import Theorems.hex_68.hex_24.Thm_Formalism_MainNotions_Gaps_CC_Surj_near_mem
import Theorems.hex_f6.hex_38.Thm_Formalism_MainNotions_Gaps_CC_Surj_sum_smul_eq
import Theorems.hex_55.hex_89.Thm_Formalism_MainNotions_Gaps_CC_Surj_bc_mulVec_incl
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_44.hex_e7.Thm_Formalism_UG_Final_RatPtsLe
import Theorems.hex_d7.hex_5d.Thm_Formalism_UG_P_global_lattice_one_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix TensorProduct NumberField IsDedekindDomain
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.CC Formalism.MainNotions.Gaps.CC.Surj
open Formalism.UG Formalism.UG.CS Formalism.UG.P
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {n : Type} [Fintype n] [DecidableEq n]
local notation "𝔸" => FiniteAdeleRing (𝓞 F) F
local notation "𝒜" => E ⊗[F] FiniteAdeleRing (𝓞 F) F
local notation "𝒮" => tensInt (F := F) (FiniteAdeleRing (𝓞 F) F) (intOE E) (intAd F)
local notation "ιA" => inclE (F := F) (E := E) (FiniteAdeleRing (𝓞 F) F)
namespace Formalism.MainNotions.Gaps.CC.Surj
theorem _root_.solution (σ : E →ₐ[F] E) (J : Matrix n n E) {I : Type} [Fintype I] (a : I → 𝔸)
    (ha : CompleteOrthogonalIdempotents a) (γ : I → GL n E) (hγ : ∀ i, γ i ∈ UJ (σ : E →+* E) J)
    (L M : Submodule (𝓞 E) (n → E)) (hMfin : Module.Finite (𝓞 E) M)
    (hMspan : Submodule.span E (M : Set (n → E)) = ⊤)
    (H1 : ∀ i, ∀ x ∈ M, Near (a i) L ((((γ i)⁻¹ : GL n E) : Matrix n n E) *ᵥ x))
    (H2 : ∀ i, ∀ l ∈ L, Near (a i) M ((γ i : Matrix n n E) *ᵥ l)) :
    ∃ g ∈ UPts σ J 𝔸, globLat g L = M := by
  have he : CompleteOrthogonalIdempotents (fun i => inclAd (E := E) (a i)) := ha.map inclAd
  refine ⟨glueGL he (fun i => bc ιA (γ i)), ?_, ?_⟩
  · refine glueGL_mem_UJ he _ _ (fun i => sigR_inclAd σ (a i)) _ fun i => ?_
    exact Formalism.UG.Final.RatPtsLe F E n σ J 𝔸 ⟨γ i, hγ i, rfl⟩
  · ext x
    constructor
    · intro hx
      have hx' : glueM (fun i => inclAd (E := E) (a i))
          (fun i => (((bc ιA (γ i))⁻¹ : GL n 𝒜) : Matrix n n 𝒜)) *ᵥ (fun i => ιA (x i)) ∈
          latS (F := F) 𝔸 𝒮 L := hx
      set u := glueM (fun i => inclAd (E := E) (a i))
          (fun i => (((bc ιA (γ i))⁻¹ : GL n 𝒜) : Matrix n n 𝒜)) *ᵥ (fun i => ιA (x i)) with hu
      have hgu : (fun i => ιA (x i)) = glueM (fun i => inclAd (E := E) (a i))
          (fun i => ((bc ιA (γ i) : GL n 𝒜) : Matrix n n 𝒜)) *ᵥ u := by
        rw [hu, Matrix.mulVec_mulVec]
        have := (glueGL he (fun i => bc ιA (γ i))).val_inv
        change glueM _ _ * glueM _ _ = 1 at this
        rw [this, Matrix.one_mulVec]
      have key : ∀ i, ∀ w ∈ latS (F := F) 𝔸 𝒮 L,
          inclAd (E := E) (a i) • (((bc ιA (γ i) : GL n 𝒜) : Matrix n n 𝒜) *ᵥ w) ∈
            latS (F := F) 𝔸 𝒮 M := by
        intro i w hw
        induction hw using Submodule.span_induction with
        | mem w hw =>
          obtain ⟨l, hl, rfl⟩ := hw
          rw [bc_mulVec_incl]
          exact near_mem (H2 i l hl)
        | zero => rw [Matrix.mulVec_zero, smul_zero]; exact zero_mem _
        | add w w' _ _ h h' => rw [Matrix.mulVec_add, smul_add]; exact add_mem h h'
        | smul s w _ h =>
          have : inclAd (E := E) (a i) • (((bc ιA (γ i) : GL n 𝒜) : Matrix n n 𝒜) *ᵥ (s • w)) =
              s • (inclAd (E := E) (a i) • (((bc ιA (γ i) : GL n 𝒜) : Matrix n n 𝒜) *ᵥ w)) := by
            rw [Subring.smul_def, Matrix.mulVec_smul, Subring.smul_def, smul_comm]
          rw [this]
          exact Submodule.smul_mem _ _ h
      have hmem : (fun i => ιA (x i)) ∈ latS (F := F) 𝔸 𝒮 M := by
        rw [sum_smul_eq he (fun i => ιA (x i))]
        refine Submodule.sum_mem _ fun i _ => ?_
        rw [hgu, ← Matrix.smul_mulVec, smul_glueM he.toOrthogonalIdempotents, Matrix.smul_mulVec]
        exact key i u hx'
      have h1 := Formalism.UG.P.global_lattice_one_holds F E n M hMfin hMspan
      rw [← h1]
      show (((1 : GL n 𝒜)⁻¹ : GL n 𝒜) : Matrix n n 𝒜) *ᵥ (fun i => ιA (x i)) ∈ latS (F := F) 𝔸 𝒮 M
      rw [inv_one, Units.val_one, Matrix.one_mulVec]
      exact hmem
    · intro hx
      show glueM (fun i => inclAd (E := E) (a i))
          (fun i => (((bc ιA (γ i))⁻¹ : GL n 𝒜) : Matrix n n 𝒜)) *ᵥ (fun i => ιA (x i)) ∈
          latS (F := F) 𝔸 𝒮 L
      rw [sum_smul_eq he (glueM _ _ *ᵥ _)]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [← Matrix.smul_mulVec, smul_glueM he.toOrthogonalIdempotents, Matrix.smul_mulVec, ← map_inv,
        bc_mulVec_incl]
      exact near_mem (H1 i x hx)
end Formalism.MainNotions.Gaps.CC.Surj

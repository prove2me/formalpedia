-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.VBGlue.finite_H_cx
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:54:54.360208+00:00
-- url     : https://prove2.me/submissions/45f6ef55-252c-4dee-b14d-242946fa961b

import Mathlib
import Definitions.hex_2c.hex_e9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_Coords
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_d0.hex_8e.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperFiniteness
import Definitions.hex_36.hex_b3.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechSeparated
import Definitions.hex_db.hex_61.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechNaturality_NaturalLeray
import Definitions.hex_d7.hex_29.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_BijectiveSmulChartSec
import Definitions.hex_d2.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSheafSecPresheaf
import Definitions.hex_42.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AffineCoverCohomologyFinite
import Definitions.hex_b1.hex_5e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_CapOComp
import Definitions.hex_b3.hex_44.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ConsCompSuccAboveZero
import Theorems.hex_0b.hex_ec.Thm_GlobalTheory_CompanionTheory_VBGlue_finite_H_of_cochain
import Theorems.hex_51.hex_64.Thm_GlobalTheory_CompanionTheory_VBGlue_isCoherent_toMod
import Theorems.hex_6f.hex_d0.Thm_GlobalTheory_CompanionTheory_VBGlue_str_eq
import Theorems.hex_11.hex_18.Thm_GlobalTheory_CompanionTheory_VBGlue_toSec_smul
import Theorems.hex_51.hex_36.Thm_GroundTheory_Arith_SchemeCoh_d_apply
import Theorems.hex_98.hex_97.Thm_GroundTheory_Arith_SchemeCoh_finite_H_of_isProper
import Theorems.hex_9c.hex_bd.Thm_GroundTheory_Arith_SchemeCoh_inter_eq_iInf
import Theorems.hex_4f.hex_34.Thm_P2M_GlobalTheory_CompanionTheory_VBGlue_toSec___cac79db4e0f6
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
universe w w' w''
namespace CrystallineSemistableComparison
variable {R : Type} [CommRing R]
attribute [local instance] Cos.ab Cos.md
end CrystallineSemistableComparison
end
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite CrystallineSemistableComparison CrystallineSemistableComparison.Pb
namespace GlobalTheory.CompanionTheory.VBGlue
open GroundTheory.Arith.SchemeCoh
universe w
section VBpart
attribute [local instance] VB.fin
variable {X : Scheme.{0}}
variable {O : Type} [CommRing O] {str : ∀ V : X.Opens, O →+* Γ(X, V)} {ι : Type} {U : ι → X.Opens}
  {K : Cos.{w} O} (V : VB str U K)
end VBpart
end GlobalTheory.CompanionTheory.VBGlue
end
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite CrystallineSemistableComparison CrystallineSemistableComparison.Pb
namespace GlobalTheory.CompanionTheory.VBGlue
variable {X : Scheme.{0}}
end GlobalTheory.CompanionTheory.VBGlue
end
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite CrystallineSemistableComparison CrystallineSemistableComparison.Pb
namespace GlobalTheory.CompanionTheory.VBGlue
variable {X : Scheme.{0}}
variable {ι : Type} {U : ι → X.Opens} {κ : ι → Type} [∀ α, Fintype (κ α)]
  (g : ∀ α β, κ α → κ β → Γ(X, U α ⊓ U β))
end GlobalTheory.CompanionTheory.VBGlue
end
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite CrystallineSemistableComparison CrystallineSemistableComparison.Pb
namespace GlobalTheory.CompanionTheory.VBGlue
open GroundTheory.Arith.SchemeCoh
universe w
section VBpart
attribute [local instance] VB.fin
variable {X : Scheme.{0}}
end VBpart
end GlobalTheory.CompanionTheory.VBGlue
end
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite CrystallineSemistableComparison CrystallineSemistableComparison.Pb
namespace GlobalTheory.CompanionTheory.VBGlue
open GroundTheory.Arith.SchemeCoh
universe w
section VBpart
attribute [local instance] VB.fin
variable {X : Scheme.{0}}
variable {O : Type} [CommRing O] {str : ∀ V : X.Opens, O →+* Γ(X, V)} {ι : Type} {U : ι → X.Opens}
  {K : Cos.{w} O} (V : VB str U K)
end VBpart
end GlobalTheory.CompanionTheory.VBGlue
end
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite CrystallineSemistableComparison CrystallineSemistableComparison.Pb
namespace GlobalTheory.CompanionTheory.VBGlue
open GroundTheory.Arith.SchemeCoh
universe w
section VBpart
attribute [local instance] VB.fin
variable {X : Scheme.{0}}
variable {O : Type} [CommRing O] {str : ∀ V : X.Opens, O →+* Γ(X, V)} {ι : Type} {U : ι → X.Opens}
  {K : Cos.{w} O} (V : VB str U K)
end VBpart
end GlobalTheory.CompanionTheory.VBGlue
end
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite CrystallineSemistableComparison CrystallineSemistableComparison.Pb
namespace GlobalTheory.CompanionTheory.VBGlue
open GroundTheory.Arith.SchemeCoh
universe w
end GlobalTheory.CompanionTheory.VBGlue
end
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite CrystallineSemistableComparison CrystallineSemistableComparison.Pb
namespace GlobalTheory.CompanionTheory.VBGlue
open GroundTheory.Arith.SchemeCoh
universe w
end GlobalTheory.CompanionTheory.VBGlue
end
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite CrystallineSemistableComparison CrystallineSemistableComparison.Pb
namespace GlobalTheory.CompanionTheory.VBGlue
variable {X : Scheme.{0}}
variable {ι : Type} {U : ι → X.Opens} {κ : ι → Type} [∀ α, Fintype (κ α)]
  (g : ∀ α β, κ α → κ β → Γ(X, U α ⊓ U β))
end GlobalTheory.CompanionTheory.VBGlue
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.VBGlue
open GroundTheory.Arith.SchemeCoh
universe w
attribute [local instance] VB.fin algebraOfOver
theorem solution : ∀ {O : Type} [CommRing O] [IsNoetherianRing O] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of O)) [IsProper q]
    {ι : Type} [Fintype ι] (U : ι → X.Opens) (hU : (⨆ α, U α) = ⊤) (ha : ∀ n (i : Fin (n + 1) → ι), IsAffineOpen (capO U i))
    (K : Cos.{1} O) (V : VB (fun W => ((Scheme.ΓSpecIso (CommRingCat.of O)).inv ≫ q.appLE ⊤ W le_top).hom) U K) (p : ℕ),
    Module.Finite O (K.cx.H p) := by
  intro O _ _ X q _ ι _ U hU ha K V p
  letI : X.Over (Spec (.of O)) := ⟨q⟩
  have hprop : IsProper (X ↘ Spec (.of O)) := ‹IsProper q›
  have hc := coc_of_VB V
  have haff : ∀ α, IsAffineOpen (U α) := fun α => by
    have := ha 0 (fun _ => α)
    have e : capO U (fun _ : Fin 1 => α) = U α := iInf_const
    rwa [e] at this
  have hcoh := isCoherent_toMod hc haff hU
  have := hcoh.1
  have hfin := finite_H_of_isProper (A := O) (toMod V.g) hcoh p
  have hfinC : Module.Finite O (cechH (modulesAb (toMod V.g)).obj U p) :=
    Module.Finite.equiv (cechHLinearEquivH U hU ha O (toMod V.g) p).symm
  refine finite_H_of_cochain (P := (modulesAb (toMod V.g)).obj) (U := U) K.cx (fun n => toCochain V n) ?_ p
    (fun c => (modulesAbMap (smulHom (toMod V.g) (algebraMap O Γ(X, ⊤) c))).hom) (fun _ _ => rfl) ?_
  · intro n x
    funext i
    rw [d_apply]
    change secRes V.g (inter_le_capO U i) (toSec V (n + 1) (K.d n x) i) = _
    rw [Cos.d_apply, map_sum, Finset.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_zsmul, Pi.smul_apply, map_zsmul, toSec_δ]
    have H := (inter_le_comp (X := X.toTopCat) U i k.succAbove).trans (inter_le_capO U (i ∘ k.succAbove))
    exact congrArg _ ((secRes_secRes V.g _ _ H _).trans
      (secRes_secRes V.g (inter_le_capO U (i ∘ k.succAbove)) (inter_le_comp (X := X.toTopCat) U i k.succAbove) H _).symm)
  · intro c x
    funext i
    change secRes V.g (inter_le_capO U i) (toSec V p (c • x) i) = _
    rw [toSec_smul, secRes_smul]
    have hs : rs (inter_le_capO U i) (((Scheme.ΓSpecIso (CommRingCat.of O)).inv ≫ q.appLE ⊤ (capO U i) le_top).hom c) =
        restrictTop (inter (X := X.toTopCat) U i) (algebraMap O Γ(X, ⊤) c) := by
      rw [str_eq, rs_trans]
      rfl
    rw [hs]
    rfl

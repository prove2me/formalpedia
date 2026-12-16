-- Prove2me | Theorems.hex_04.hex_97.Thm_GlobalTheory_SumDeg_val_tau
-- name    : GlobalTheory.SumDeg.val_tau
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T12:18:08.076686+00:00
-- url     : https://prove2.me/theorems/049752e3-cd7b-518f-b935-1d885e2ec56b
-- title:
--   Sum Deg: val tau
-- statement:
--   The Sum Deg construction uses the val tau property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsProductDegenerationDataSum.lean#L457-L481
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsProductDegenerationDataSum.lean#L457-L481

import Mathlib
import Definitions.hex_5f.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSumPolAV
import Definitions.hex_e3.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsProductPrincipallyPolarisedAbelianSchemeStatement
import Definitions.hex_58.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_PsiInOfComponent
import Definitions.hex_20.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsProductDegenerationDataSum
import Theorems.hex_36.hex_ae.Thm_GlobalTheory_ConstFam_val_tau
import Theorems.hex_7e.hex_ab.Thm_GlobalTheory_IotaInj_val_tau
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_1a.hex_bf.Thm_GlobalTheory_SelfUnif_val_tau
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_fd.hex_5b.Thm_GlobalTheory_TauPull_val_tau
import Theorems.hex_3e.hex_c6.Thm_GlobalTheory_TauValues_val_tau
import Theorems.hex_db.hex_bd.Thm_GlobalTheory_Toroidal_IsMonomial_tau
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val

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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.MumProd
open GlobalTheory GlobalTheory.SumDeg
variable {R : Type} [CommRing R] [IsDomain R] (D₁ D₂ : DegPre R) (P : PolAV (Spec (CommRingCat.of R)))
  (a₁ : P.A ⟶ D₁.P.A) (a₂ : P.A ⟶ D₂.P.A) [IsMonHom a₁] [IsMonHom a₂]
variable [IsIso (lift a₁ a₂)]
variable (h : P.L = sL D₁ D₂ P a₁ a₂)

theorem GlobalTheory.SumDeg.val_tau (p q : D₁.X × D₂.X) {y : (TK R).left} {J} (hJ : Good (sL D₁ D₂ P a₁ a₂) y J)
    {J₁} (hJ₁ : Good D₁.P.L y J₁) {J₂} (hJ₂ : Good D₂.P.L y J₂)
    (f : ((TK R).left ⟶ P.A.left) → ((TK R).left.presheaf.stalk y)ˣ)
    (hf : f = chg₂ D₁.P.L D₂.P.L a₁.left a₂.left y J J₁ J₂) (u v : TK R ⟶ P.A)
    (hu : u = toUnit _ ≫ sC D₁ D₂ P a₁ a₂ p) (hv : v = toUnit _ ≫ sC D₁ D₂ P a₁ a₂ q) :
    val ((sumPre D₁ D₂ P a₁ a₂ h).tau p q) (𝟙 _) y J =
      (f (u * v).left)⁻¹ * f u.left * f v.left * (f (1 : TK R ⟶ P.A).left)⁻¹ *
        (val (D₁.tau p.1 q.1) (𝟙 _) y J₁ * val (D₂.tau p.2 q.2) (𝟙 _) y J₂) := by sorry

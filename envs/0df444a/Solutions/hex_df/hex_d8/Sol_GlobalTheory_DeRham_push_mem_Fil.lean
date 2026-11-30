-- Prove2me | solution 1 for GlobalTheory.DeRham.push_mem_Fil
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T00:31:07.530991+00:00
-- url     : https://prove2.me/submissions/8f76455f-f527-484d-8d9b-e388035cdf52

import Mathlib
import Definitions.hex_3b.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CrystallineConnectionFormCoboundaryZero
import Definitions.hex_bb.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomLieEquivScalarTmul
import Definitions.hex_f6.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_RosatiAdj
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Theorems.hex_21.hex_56.Thm_GlobalTheory_Cris_IsMor_cl_pullForm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory MonObj TensorProduct DividedPowers
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding epsScale
open ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.GrpTangent GlobalTheory.CatCoh GlobalTheory.Cris
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.DeRham
variable {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] {I : Ideal R} {I' : Ideal R'}
  {I'' : Ideal R''} {S S' S'' : Scheme.{0}}
variable (A B : Over (Sp R)) [GrpObj A] [GrpObj B]
variable {A B}
namespace GlobalTheory.DeRham
theorem _root_.solution (f : A ⟶ B) [IsMonHom f] {h : HdR A} (hh : h ∈ Fil A) :
    push (dp0 R) (𝟙 _) f h ∈ Fil B := by
  rw [mem_Fil] at hh ⊢
  intro g hg
  have e := (homMor (dp0 R) (𝟙 _) f).isMor.cl_pullForm g
  have hg' : Form.cl _ ((homMor (dp0 R) (𝟙 _) f).isMor.pullForm g) ∈ primDR A := by
    rw [e]; exact (homMor (dp0 R) (𝟙 _) f).pullback_mem_primitive hg
  have e' : primPull (dp0 R) (𝟙 _) f ⟨_, hg⟩ = ⟨_, hg'⟩ := Subtype.ext e.symm
  show h (primPull (dp0 R) (𝟙 _) f ⟨_, hg⟩) = 0
  rw [e']
  exact hh _ hg'
end GlobalTheory.DeRham

-- Prove2me | solution 1 for GlobalTheory.SpaceMove.move
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T14:02:24.501328+00:00
-- url     : https://prove2.me/submissions/35fa0f69-868e-49d9-9da9-4936b8960245

import Mathlib
import Definitions.hex_07.hex_76.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_MemHalfCosetSelf
import Definitions.hex_a0.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefiniteBottomTripleTransportSameRanksConstants
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Theta IsDedekindDomain NumberField Finset MeasureTheory
open GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.FunObj.SqNum GlobalTheory.RowTest
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.SpaceMove
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle Matrix
open scoped TensorProduct
variable {D : D7}
namespace GlobalTheory.SpaceMove
theorem _root_.solution {T : Type} {a a' d b b' k : ℕ} {G : Gm D a} {G' : Gm D a'} {H : Gm D d} (X : TriM T G G' H)
    (G₁ : Gm D b) (G₁' : Gm D b') (H₁ : Gm D k) (h1 : a = b) (h2 : a' = b') (h3 : d = k) (e1 : G₁ = 1) (e2 : G₁' = 1)
    (e3 : H₁ = 1) (s1 : X.rA.IsStd G) (s2 : X.rA'.IsStd G') (s3 : X.rW.IsStd H) (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D)
    (α β : T → ((AE D)ˣ →* Circle)) (νH : T → Formalism.L2.Host.HChar D.host.E) (S : T → Finset (Formalism.L2.DIV.Pl D.host.E))
    (hX : X.Is ψ θ α β νH S) :
    ∃ X₁ : TriM T G₁ G₁' H₁, X₁.rA.IsStd G₁ ∧ X₁.rA'.IsStd G₁' ∧ X₁.rW.IsStd H₁ ∧ X₁.Is ψ θ α β νH S ∧
      ∀ c, X₁.IsConst ψ θ c → X.IsConst ψ θ c := by
  subst h1 h2 h3
  obtain rfl : G = G₁ := s1.1.trans e1.symm
  obtain rfl : G' = G₁' := s2.1.trans e2.symm
  obtain rfl : H = H₁ := s3.1.trans e3.symm
  exact ⟨X, s1, s2, s3, hX, fun _ h => h⟩
end GlobalTheory.SpaceMove

-- Prove2me | solution 1 for GlobalTheory.BesselChar.besChar_formula
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T09:12:33.9551+00:00
-- url     : https://prove2.me/submissions/4cf1efca-5e7e-42ff-b2b3-94ef072713e0

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdelicDataRowMeasureScaleTrivialTuple
import Definitions.hex_36.hex_30.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_EmbRelExistsUnique
import Definitions.hex_c7.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BesselCharacterGenericCharacterLaws
import Theorems.hex_63.hex_10.Thm_GlobalTheory_BesselChar_coordSum_eq
import Theorems.hex_fb.hex_01.Thm_GlobalTheory_BesselChar_map_leftInv
import Theorems.hex_71.hex_a1.Thm_GlobalTheory_BesselChar_besChar_eq
import Theorems.hex_05.hex_5c.Thm_GlobalTheory_BesselChar_exists_coords

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.BesselChar
variable {D : D7}
local infixl:70 " *ₘ " => HMul.hMul
variable {A B : HSp D} {ι : A.V →ₗ[D.host.E] B.V}
namespace GlobalTheory.BesselChar
theorem _root_.solution (ψ : AddChar (AF D.host.F) ℂ) (d : BesDat A B ι) (L : Matrix (Fin d.ρ) (Fin B.rank) D.host.E)
    (hL : L * d.e = 1) (g : GA D B) (hg : g ∈ NFlag B d.e) :
    besChar ψ d g = ψ (Algebra.trace (AF D.host.F) (AE D) (coordSum (fun i => incA D (d.c i))
      (L.map (incA D)) (d.e.map (incA D)) (ratV d.z) (Formalism.L2.Theta.mt B g))) := by
  obtain ⟨T, b, -, h1, h2⟩ := exists_coords d g hg
  rw [coordSum_eq _ (map_leftInv (incA D) hL) h1 h2]
  exact besChar_eq ψ d g T b h1 h2
end GlobalTheory.BesselChar

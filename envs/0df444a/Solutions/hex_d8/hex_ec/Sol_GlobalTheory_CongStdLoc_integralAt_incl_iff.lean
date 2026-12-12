-- Prove2me | solution 1 for GlobalTheory.CongStdLoc.integralAt_incl_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T10:44:55.556519+00:00
-- url     : https://prove2.me/submissions/b2741a96-6882-42b6-9887-609319f847f2

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_33.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalizedLatticeEqOfAdelicMatricesAgreeAtPlace
import Definitions.hex_11.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicMatrixCongruenceMoveRationalFrame
import Definitions.hex_f0.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TypePrimeFramesRightTranslateDifferIntegralGL
import Definitions.hex_a5.hex_83.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicLatticeSpec
import Definitions.hex_3d.hex_0d.Def_Formalism_LocalToGlobal_Columns_AdelicLemmas
import Definitions.hex_b2.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DatumJetsTranslate
import Definitions.hex_86.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalisationEqStdAtOfCongruentOneAtPrime
import Theorems.hex_9c.hex_d1.Thm_GlobalTheory_CongStdLoc_incl_mem_hatL_iff
import Theorems.hex_95.hex_9a.Thm_GlobalTheory_CongStdLoc_iA_smul_incl
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_79.hex_7c.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_B5_AdmissibleUnits_span
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.UG Formalism.L2.Col Formalism.L2.PairingIndexBounds.F Formalism.MainNotions.G.KAat Formalism.L2.Forms Formalism.L2.Ker Formalism.MainNotions Formalism.L2.DIV Formalism.MainNotions.G GlobalTheory.TwU GlobalTheory.TwV
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CongStdLoc
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] {N : ℕ}
local notation "𝔸" => FiniteAdeleRing (𝓞 F) F
variable {P : HeightOneSpectrum (𝓞 E)} {L : Submodule (𝓞 E) (Fin N → E)}
namespace GlobalTheory.CongStdLoc
theorem _root_.solution (hL : L.FG) (hspan : Submodule.span E (L : Set (Fin N → E)) = ⊤) (u : Fin N → E) :
    HP P L (fun i => iA F E (u i)) ↔ u ∈ Formalism.HermitianLatticesTheory.localization₂ P.asIdeal L := by
  show _ ↔ ∃ s ∈ P.asIdeal.primeCompl, s • u ∈ L
  constructor
  · rintro ⟨s, hs, h⟩
    rw [iA_smul_incl, incl_mem_hatL_iff hL hspan] at h
    exact ⟨s, hs, h⟩
  · rintro ⟨s, hs, h⟩
    exact ⟨s, hs, by rw [iA_smul_incl, incl_mem_hatL_iff hL hspan]; exact h⟩
end GlobalTheory.CongStdLoc

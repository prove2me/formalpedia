-- Prove2me | solution 2 for GlobalTheory.FinalJoin.CondTest.exists_deltaOK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T10:18:25.869681+00:00
-- url     : https://prove2.me/submissions/525058ba-aa93-46f6-b503-9c2af9a76e29

import Mathlib
import Definitions.hex_52.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_XiValIffXiAt
import Definitions.hex_11.hex_78.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsCoeffCurveOver
import Definitions.hex_14.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsDeltaDatLargeCoeff
import Definitions.hex_8f.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicCompletionFractionalIdealProperties
import Definitions.hex_de.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianCodeWordStagesRingOfIntegersFull
import Definitions.hex_6e.hex_91.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianCodeWordStagesHasRootOfUnity
import Definitions.hex_d5.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_IntegralOfMemIntAE
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_b4.hex_b4.Thm_GlobalTheory_SplitPrimeData_exists_deltaDat_large_coeff
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_06.hex_18.Thm_ReciprocityTheory_PGsh_a1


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
open GlobalTheory GlobalTheory.FinalJoin GlobalTheory.FinalJoin.CondTest
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.FinalJoin.CondTest
theorem _root_.solution {E : Type} [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E)
    (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (h1 : 1 ≤ Dw.p + Dw.q) (hA : l.A = 1) (p : ℕ)
    (hp : p.Prime) (h5 : 5 ≤ p) (hc : p.Coprime l.M) (hj : jacobiSym (-(H.d : ℤ)) p = 1) :
    ∃ (I : Ideal (𝓞 E)) (c' : Coeff l), c.F ≤ c'.F ∧ ∀ c'' : Coeff l, c'.F ≤ c''.F → ∀ n : ℕ,
      ∃ d : DeltaDat Xo c'' n, DeltaOK d p I := by
  obtain ⟨I, c', hle, h⟩ := GlobalTheory.SplitPrimeData.exists_deltaDat_large_coeff E H Dw l Xo c h1 hA p hp h5 hc hj
  refine ⟨I, c', hle, fun c'' h'' n => ?_⟩
  obtain ⟨d, a1, a2, a3, a4, a5, a6, a7, a8⟩ := h c'' h'' n
  exact ⟨d, ⟨a1, a2, a3, a4, a5⟩, ⟨a6, a7⟩, a8⟩
end GlobalTheory.FinalJoin.CondTest

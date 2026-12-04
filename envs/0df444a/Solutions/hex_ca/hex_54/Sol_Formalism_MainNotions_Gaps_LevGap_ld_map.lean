-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.LevGap.ld_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T13:14:23.697192+00:00
-- url     : https://prove2.me/submissions/3e81e568-dfc2-4e8d-a7aa-f4b695f21ee0

import Definitions.hex_5b.hex_a9.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapFacts
import Definitions.hex_a8.hex_19.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLat
import Definitions.hex_ea.hex_47.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLoc
import Definitions.hex_ce.hex_b6.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_GlintPrincRelIndexNeZero
import Definitions.hex_e3.hex_f1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_AfsplitB
import Definitions.hex_ed.hex_8e.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Stabfin
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_6f.hex_b3.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapTop
import Theorems.hex_19.hex_74.Thm_Formalism_MainNotions_Gaps_LevGap_lbV_le_ldV
import Theorems.hex_02.hex_8e.Thm_Formalism_MainNotions_Gaps_LevGap_ld_sub

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.LevGap
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions
open scoped TensorProduct
open Formalism.MainNotions.Gaps.LG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {n : Type} [Fintype n] [DecidableEq n]
variable {k : ℕ} (P : Par F E k) (v : HeightOneSpectrum (𝓞 F))
namespace Formalism.MainNotions.Gaps.LevGap
theorem _root_.solution {d : ℕ} (hL : P.LbOK d) (hT : P.T ≠ 0) (N : ℕ)
    (hN : ∀ j, (N : E) • (Pi.single j 1 : Fin k → E) ∈ P.Lb)
    (g : GL (Fin k) (E ⊗[F] v.adicCompletion F)) (hg : CongAt v (N * P.T) g)
    {y : Fin k → E ⊗[F] v.adicCompletion F} (hy : y ∈ P.LdV v) :
    (g : Matrix (Fin k) (Fin k) (E ⊗[F] v.adicCompletion F)) *ᵥ y ∈ P.LdV v := by
  have h := add_mem (lbV_le_ldV P v hL (ld_sub P v hL hT N hN g hg hy)) hy
  rwa [sub_add_cancel] at h
end Formalism.MainNotions.Gaps.LevGap

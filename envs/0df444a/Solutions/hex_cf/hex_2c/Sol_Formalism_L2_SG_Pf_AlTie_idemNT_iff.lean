-- Prove2me | solution 1 for Formalism.L2.SG.Pf.AlTie.idemNT_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T20:53:17.782066+00:00
-- url     : https://prove2.me/submissions/1d9736c4-ea4b-42f0-ab9e-6cfd38a53b49

import Mathlib
import Definitions.hex_36.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_LocVol
import Definitions.hex_e5.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_DataInst
import Definitions.hex_a6.hex_d3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_AFTransport
import Definitions.hex_ae.hex_ce.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocalAdditiveCharContinuous
import Definitions.hex_b9.hex_ef.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_AlTiePl
import Theorems.hex_e1.hex_23.Thm_Formalism_L2_SG_Pf_AlTie_tensFrom_tensTo
import Theorems.hex_ff.hex_b8.Thm_Formalism_L2_SG_Pf_AlTie_tensTo_tensFrom
import Theorems.hex_e0.hex_45.Thm_Formalism_L2_SG_Pf_AlTie_idemNT_of
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AlTie
open NumberField IsDedekindDomain
open scoped TensorProduct
namespace Formalism.L2.SG.Pf.AlTie
theorem _root_.solution {F E F' E' : Type} [Field F] [NumberField F] [Field F'] [NumberField F'] [CommRing E] [Algebra F E]
    [CommRing E'] [Algebra F' E'] (j : F ≃+* F') (k : E ≃+* E')
    (hjk : ∀ a : F, k (algebraMap F E a) = algebraMap F' E' (j a)) (v : HeightOneSpectrum (𝓞 F)) :
    IdemNT (v.adicCompletion F ⊗[F] E) ↔ IdemNT ((mapPl j v).adicCompletion F' ⊗[F'] E') := ⟨idemNT_of (tensTo j k hjk v) (tensFrom j k hjk v) (tensFrom_tensTo j k hjk v),
    idemNT_of (tensFrom j k hjk v) (tensTo j k hjk v) (tensTo_tensFrom j k hjk v)⟩
end Formalism.L2.SG.Pf.AlTie

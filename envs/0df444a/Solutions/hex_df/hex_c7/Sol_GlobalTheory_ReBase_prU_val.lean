-- Prove2me | solution 1 for GlobalTheory.ReBase.prU_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:07:07.589734+00:00
-- url     : https://prove2.me/submissions/a05f5741-1a58-4db7-8f7f-75d81686fa77

import Mathlib
import Definitions.hex_53.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicWeilRepSchrodingerModelUnique
import Definitions.hex_89.hex_d0.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ProductMap
import Definitions.hex_2a.hex_e5.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ReBaseArch
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped Matrix TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ReBase
variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A] {ι : Type} [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.ReBase
theorem _root_.solution (c : A →ₐ[R] A) (J : Matrix ι ι A) (e : R) (he : e * e = e) (g : UG c J) :
    (prU c J e he g).1.1 = e • g.1.1 + (1 - e) • 1 := rfl
end GlobalTheory.ReBase

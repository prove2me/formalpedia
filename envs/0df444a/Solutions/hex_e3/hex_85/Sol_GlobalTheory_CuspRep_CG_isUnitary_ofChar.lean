-- Prove2me | solution 1 for GlobalTheory.CuspRep.CG.isUnitary_ofChar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T05:31:03.702255+00:00
-- url     : https://prove2.me/submissions/1c75ddd2-2537-4c6f-895c-762e8d0b2822

import Mathlib
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_ac.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatVecUOfIsSphericalU
import Definitions.hex_01.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__NotIsGenericDetRepTwo_461173a5118a9903
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Theorems.hex_fb.hex_46.Thm_GlobalTheory_CuspRep_CG_hasCentChar_ofChar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.L2.Host GlobalTheory.LFun
open GlobalTheory GlobalTheory.CuspRep
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
open GlobalTheory.CuspRep.CG
namespace GlobalTheory.CuspRep.CG
theorem _root_.solution {χ : HChar E} (h : χ.IsUnitary) : (ofChar χ).IsUnitary := ⟨χ, h, hasCentChar_ofChar χ⟩
end GlobalTheory.CuspRep.CG

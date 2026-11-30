-- Prove2me | solution 1 for GlobalTheory.LevGlue.compat_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:20:15.633532+00:00
-- url     : https://prove2.me/submissions/11fd321a-1086-4799-af9c-de2b354c300b

import Mathlib
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_95.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerTowerQqPowLevelEqQ
import Definitions.hex_20.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDlogDerivationsGluedTowerLevels
import Theorems.hex_ce.hex_8d.Thm_GlobalTheory_KumDlog_IsDer_adjoin
import Theorems.hex_0b.hex_26.Thm_GlobalTheory_KumDlog_IsDer_mono
import Theorems.hex_d5.hex_c0.Thm_GlobalTheory_KumDlog_IsDer_sub
import Theorems.hex_38.hex_ad.Thm_GlobalTheory_KumDlog_Lev_int
import Theorems.hex_af.hex_1b.Thm_GlobalTheory_KumDlog_Lev_mono
import Theorems.hex_05.hex_09.Thm_GlobalTheory_KumDlog_qq_mem_Lev
import Theorems.hex_9a.hex_2a.Thm_GlobalTheory_KumDlog_zeta_mem_Lev


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LevGlue
open GlobalTheory.K5 GlobalTheory.KumDlog
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (O0 p) Ω]
namespace GlobalTheory.LevGlue
theorem _root_.solution (T : Tower p Ω) {m n : ℕ} (hmn : m ≤ n) {D D' : Ω → Ω}
    (hD : IsDer (Lev T n) D) (hD' : IsDer (Lev T m) D')
    (hz : IsInt p (D (T.ζ m) - D' (T.ζ m))) (hq : IsInt p (D (T.qq m) - D' (T.qq m))) :
    ∀ x ∈ Lev T m, IsInt p (D x - D' x) :=
  IsDer.adjoin (t := {T.ζ m, T.qq m}) (IsDer.sub (hD.mono (Lev_mono T hmn)) hD') (Lev_int T m)
    (by rintro x (rfl | rfl); exacts [zeta_mem_Lev T m, qq_mem_Lev T m])
    (by rintro x (rfl | rfl); exacts [hz, hq])
end GlobalTheory.LevGlue

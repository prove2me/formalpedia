-- Prove2me | Theorems.hex_11.hex_c8.Thm_LateralTheory_E_LeafCoprodPf_gen_res
-- name    : LateralTheory.E.LeafCoprodPf.gen_res
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:05:11.350456+00:00
-- url     : https://prove2.me/theorems/11c8644b-7201-4a07-94af-5dcb13cff088
-- title:
--   Leaf Coprod Pf: gen res
-- statement:
--   The Leaf Coprod Pf construction uses the gen res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafCoprodPf.lean#L66-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafCoprodPf.lean#L66-L70

import Definitions.hex_d2.hex_3e.Def_Development_EtaleCohomology_EtaleSheaves_LeafCompPf
import Definitions.hex_d9.hex_e9.Def_Development_EtaleCohomology_EtaleSheaves_LSchClsPfYon
import Definitions.hex_57.hex_1d.Def_Development_EtaleCohomology_WeilConjectures_GlueOfSig
import Definitions.hex_c0.hex_f2.Def_Development_EtaleCohomology_TateTwists_EtaleChainCochainEvalDifferentialFormulaHolds
import Definitions.hex_01.hex_2c.Def_Development_EtaleCohomology_EtaleSheaves_LeafCoprodPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafCoprodPf
variable (R : Type) [CommRing R]
variable {m : ℕ} (Z : Fin m → Scheme.{0})

theorem LateralTheory.E.LeafCoprodPf.gen_res (j t : Fin m) : Sec.res (Sigma.ι Z t) (gen R Z j) =
    Pi.single (M := fun t => Sec ((free R).obj (yoneda.obj (Z j))) (Z t)) j (freeGen R _ (Z j) (𝟙 (Z j))) t := by sorry

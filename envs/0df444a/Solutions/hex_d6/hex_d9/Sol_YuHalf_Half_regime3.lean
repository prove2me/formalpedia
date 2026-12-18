-- Prove2me | solution 1 for YuHalf.Half.regime3
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-18T00:51:56.363124+00:00
-- url     : https://prove2.me/submissions/ca31e03e-e467-440b-ad69-2636a0cd59a7

import Definitions.hex_07.hex_3a.Def_YuHalf_Spec
import Definitions.hex_98.hex_c9.Def_QStab_Spec
import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure
import Definitions.hex_18.hex_b3.Def_SymQStabBridge
import Definitions.hex_3e.hex_17.Def_YuHalf_Cert_Stage2Assembly

set_option autoImplicit false

/-- The certified mid band, in the YuHalf vocabulary.  This is a restriction of
    the upstream certified theorem (C) Theorem half, QStab.halfOrderOld_both.1
    (= QStab.Spec.DictatorInequality R_old), published in the card
    Definitions.Def_YuHalf_Cert_Stage2Assembly.  The YuHalf and QStab
    specifications are byte-identical copies, so the hypotheses and the
    conclusion transfer by rfl - no bridge lemma is invoked and nothing is
    cited by name.  All absolute values use the bare abs function. -/
theorem solution :
    ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
      YuHalf.Spec.IsBalanced f → YuHalf.Spec.IsBounded f → 13 / 25 ≤ abs ρ → abs ρ ≤ QStab.Spec.R_old →
        0 ≤ YuHalf.Spec.deficit ρ f := by
  intro N f ρ hbal hbd hlo hhi
  have hold := QStab.halfOrderOld_both.1 N f ρ hbal hbd hhi
  exact hold

-- Prove2me | solution 1 for YuHalf.Half.lowMidBoundedEq
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-18T01:21:03.978683+00:00
-- url     : https://prove2.me/submissions/c569c091-b14b-4c16-a840-31eb66c59cc9

import Definitions.hex_07.hex_3a.Def_YuHalf_Spec
import Definitions.hex_98.hex_c9.Def_QStab_Spec
import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure
import Definitions.hex_18.hex_b3.Def_SymQStabBridge
import Definitions.hex_3e.hex_17.Def_YuHalf_Cert_Stage2Assembly

set_option autoImplicit false

/-- The certified radius band, in the YuHalf vocabulary: a restriction of the upstream
    certified theorem (C) Theorem half, QStab.halfOrderOld_both, published in
    Definitions.Def_YuHalf_Cert_Stage2Assembly.  YuHalf.Spec and QStab.Spec are
    byte-identical copies, so the transfer is by rfl: no bridge lemma is invoked and
    nothing is cited by name.  All absolute values use the bare abs function. -/
theorem solution :
    ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
      YuHalf.Spec.IsBalanced f → YuHalf.Spec.IsBounded f → 0 < abs ρ → abs ρ ≤ QStab.Spec.R_old →
        (YuHalf.Spec.deficit ρ f = 0 ↔ YuHalf.Spec.IsDictator f) := by
  intro N f ρ hbal hbd h0 hρ
  have hold := QStab.halfOrderOld_both.2 N f ρ hbal hbd h0 hρ
  constructor
  · intro hz
    have hz' : QStab.Spec.deficit ρ f = 0 := hz
    have hd : QStab.Spec.IsDictator f := hold.mp hz'
    exact hd
  · intro hd
    exact hold.mpr hd

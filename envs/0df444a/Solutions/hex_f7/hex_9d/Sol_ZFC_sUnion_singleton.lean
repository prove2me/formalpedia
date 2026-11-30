-- Prove2me | solution 1 for ZFC.sUnion_singleton
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-29T12:48:05.657285+00:00
-- url     : https://prove2.me/submissions/24773da2-72f3-47f9-aef2-89c9ff7678a1

import Mathlib.SetTheory.ZFC.Basic
import Definitions.hex_d1.hex_c7.Def_ZFC_ops


universe u
namespace ZFC

theorem _root_.solution {x : ZFC.{u}} : ⋃₀ ({x} : ZFC) = x := by
  exact _root_.ZFSet.sUnion_singleton


end ZFC
